(*                              SITE towrite_proof_r2, UBSan twin (        R3,    ,                                         ), of                                 , from 11-15
   D17b/DU/Pf/F_vfprintf.v l.58 (towrite_proof : towrite_stmt; towrite_stmt from D17b/DU/Pf/F_printf_iface, built in w2), carried to r2          UBSAN (pin                     , lps         ): the r2 UBSan address
   table AddrU and image DUImg of w2. Same text as the plain site with D17b.DP -> D17b.DU, AddrP -> AddrU, DPImg -> DUImg (the
   w2 DU and DP texts of the lemma differ only in those names and in comments,                          ). musl __towrite at AddrU.f___towrite.
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.towrite_proof_r2. Proof: du/towrite_proof_r2_proof.v (      ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.

Definition towrite_proof_r2_stmt : Prop := towrite_stmt.
