(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateGz DeflateInvKeep DeflateInv RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 RefDeflateRel DeflInvCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvMain DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeqEarlyU ZdCpPrimU ZdCpFrontU ZdCpCoreU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDeflStmtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefl0U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflInvGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflInvG7U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflInvG11U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflInvG12U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflResGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdLvKeepU.
Import ListNotations.

Local Open Scope Z_scope.

Lemma front_blocks_cond : forall gzh s f t, front_spec_g gzh s f = FrontBlocks t -> blocks_cond t f = true.
Proof.
  intros gzh s f t. unfold front_spec_g.
  destruct (f1_spec s f) as [[a c]|]; [discriminate |].
  destruct (f2_spec s f) as [a c | a | a]; [discriminate | |].
  - destruct (f3g_spec gzh a) as [b [rc|]]; [discriminate |]. unfold blocks_or_idle.
    destruct (blocks_cond b f) eqn:BC; [intros E; injection E as <-; exact BC |].
    destruct (f =? Z_NO_FLUSH); discriminate.
  - unfold blocks_or_idle. destruct (blocks_cond a f) eqn:BC; [intros E; injection E as <-; exact BC |].
    destruct (f =? Z_NO_FLUSH); discriminate.
Qed.

Lemma level_core_g : forall gzh s f, ds_level (fst (deflate_core_g gzh s f)) = ds_level s.
Proof.
  intros gzh s f. rewrite deflate_core_g_front. pose proof (p5_front_g f gzh s) as QF.
  pose proof (front_blocks_cond gzh s f) as FB.
  destruct (front_spec_g gzh s f) as [a rc | t | t]; destruct (pf5_phi _ _ QF) as (_ & _ & L).
  - exact L.
  - pose proof (FB t eq_refl) as BC.
    pose proof (ZdLvKeepU.lvk_deflate_blocks t f) as K. rewrite deflate_blocks_eq, BC in K.
    unfold ZdLvKeepU.lvk in K.
    destruct (blocks_body t f) as [s2 [rc|]]; cbn [fst] in K |- *; injection K as _ _ _ _ _ _ _ _ K; [congruence |].
    destruct (pf5_phi _ _ (p5_tail s2 f)) as (_ & _ & T). congruence.
  - destruct (pf5_phi _ _ (p5_tail t f)) as (_ & _ & T). congruence.
Qed.
