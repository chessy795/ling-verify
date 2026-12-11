.libPaths(c("F:/MovedFromC/claude/ling_verify/rlib", .libPaths()))
suppressPackageStartupMessages({
  library(quanteda)
  library(quanteda.textstats)
})

df <- read.delim("F:/MovedFromC/claude/ling_verify/corpora_1500_local.tsv",
                 stringsAsFactors = FALSE, quote = "\"", encoding = "UTF-8")

corpora <- c("pydoc_tech", "ted2020_talks", "ami_meetings")
cat("Loaded rows:", nrow(df), "\n")

summary_rows <- list()

for (cn in corpora) {
  sub <- df[df$corpus == cn, ]
  # 1. Clean alphabetic tokens for exact lexdiv comparison with Python
  tok_alpha <- tokens(sub$alpha_text, what = "fastestword")
  dfm_alpha <- dfm(tok_alpha)

  ld <- textstat_lexdiv(dfm_alpha, measure = c("TTR", "K", "I", "Maas"))
  maas_mean <- mean(ld$Maas, na.rm = TRUE)
  ki <- ld$K * ld$I
  ki_mean <- mean(ki[is.finite(ki) & ld$K > 0], na.rm = TRUE)

  # 2. Corpus-level leakage test: MATTR(50) & MSTTR(50) BEFORE vs AFTER appending ONE 10-word doc!
  ld_clean <- textstat_lexdiv(tok_alpha, measure = c("MATTR", "MSTTR"),
                              MATTR_window = 50L, MSTTR_segment = 50L)
  tok_plus1 <- tokens(c(sub$alpha_text, "this is a very short ten word sentence for testing"),
                      what = "fastestword")
  suppressWarnings({
    ld_polluted <- textstat_lexdiv(tok_plus1, measure = c("MATTR", "MSTTR"),
                                   MATTR_window = 50L, MSTTR_segment = 50L)
  })
  ld_polluted <- ld_polluted[1:nrow(sub), ]

  mattr_diff <- abs(ld_polluted$MATTR - ld_clean$MATTR)
  msttr_diff <- abs(ld_polluted$MSTTR - ld_clean$MSTTR)
  mattr_changed_pct <- 100 * mean(mattr_diff > 1e-9, na.rm = TRUE)
  msttr_changed_pct <- 100 * mean(msttr_diff > 1e-9, na.rm = TRUE)
  mattr_rho <- suppressWarnings(cor(ld_clean$MATTR, ld_polluted$MATTR, method = "spearman", use = "complete.obs"))
  msttr_rho <- suppressWarnings(cor(ld_clean$MSTTR, ld_polluted$MSTTR, method = "spearman", use = "complete.obs"))

  # 3. Readability on raw texts
  rd <- textstat_readability(sub$raw_text, measure = c("Dale.Chall.old", "Dale.Chall", "FOG", "Spache", "Spache.old"))

  cat(sprintf("\n=== R quanteda.textstats 0.97.2 [%s] (n=%d) ===\n", cn, nrow(sub)))
  cat(sprintf("  Maas mean = %.6f | Yule K*I mean = %.2f (%.2f%% of 10000)\n",
              maas_mean, ki_mean, 100 * ki_mean / 10000))
  cat(sprintf("  MATTR(+1 short doc): changed=%.1f%%, mean |diff|=%.4f, max=%.4f, rho=%.4f\n",
              mattr_changed_pct, mean(mattr_diff), max(mattr_diff), mattr_rho))
  cat(sprintf("  MSTTR(+1 short doc): changed=%.1f%%, mean |diff|=%.4f, max=%.4f, rho=%.4f\n",
              msttr_changed_pct, mean(msttr_diff), max(msttr_diff), msttr_rho))
  cat(sprintf("  Readability means: DC.old=%.3f | DC.new=%.3f | FOG=%.3f | Spache(1974)=%.3f | Spache.old(1953)=%.3f\n",
              mean(rd$Dale.Chall.old, na.rm=TRUE), mean(rd$Dale.Chall, na.rm=TRUE),
              mean(rd$FOG, na.rm=TRUE), mean(rd$Spache, na.rm=TRUE), mean(rd$Spache.old, na.rm=TRUE)))

  # Save per-doc CSV for exact Python-vs-R pairing & plotting!
  per_doc <- data.frame(
    doc_id = sub$doc_id,
    corpus = cn,
    q_maas = ld$Maas,
    q_yule_k = ld$K,
    q_yule_i = ld$I,
    q_mattr_clean = ld_clean$MATTR,
    q_mattr_polluted = ld_polluted$MATTR,
    q_msttr_clean = ld_clean$MSTTR,
    q_msttr_polluted = ld_polluted$MSTTR,
    q_dc_old = rd$Dale.Chall.old,
    q_dc_new = rd$Dale.Chall,
    q_fog = rd$FOG,
    q_spache_1974 = rd$Spache,
    q_spache_1953 = rd$Spache.old
  )
  summary_rows[[cn]] <- per_doc
}

all_r <- do.call(rbind, summary_rows)
write.csv(all_r, "F:/MovedFromC/claude/ling_verify/quanteda_per_doc.csv", row.names = FALSE)
cat("\nSaved F:/MovedFromC/claude/ling_verify/quanteda_per_doc.csv (", nrow(all_r), "rows )\n")
