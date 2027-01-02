(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/I7S/S_CodelensL.v, SHA-256
   4b030e3ad5e43307eea8767e16b3a9956d28ccf9247bbf6fe7e0c8be0b9f139e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/I7S/S_Head.v, SHA-256
   12f73ec48373b90a8220205cd0e68decd99cf12ecfde83375bd434cbb5b24d74; 2 files joined in one, each a module with its old
   name; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/I7S/S_HeadAndS_CodelensL.v, SHA-256
   fb3c9bad876cc28bdaae42ad9034784b876ae003cc420bc1401f09a7ac21c51a; with the module paths and addresses of this target.
   *)
(* 2 modules, each named after the file that it was; other files name them S_HeadAndS_CodelensL.<module>:
   S_CodelensL, S_Head. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout LinuxProcessSem.Fs
  LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr
  Riscv.Decode Riscv.DecodeC Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees InflateFastAnd2More InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require PropExec
  WalkBasicsAndTraceLemmas_SeqExec StoreOkAnd2More TraceLemmas_Files.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.I7S Require BaseAndClDefs
  S_TypeAndS_StoredA S_MatchL S_DistL S_HeadA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IConj.

Module S_CodelensL.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateFastAnd2More.InftreesCoverage InflateInvTabAndInflateInv.InflateInv InflateInvTabAndInflateInv.InflateInvTab.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Import StoreOkAnd2More.StoreOk.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.ShapeAlg.
Import BaseAndClDefs.SBase.
Import S_TypeAndS_StoredA.S_Type
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.I7S.S_MatchL
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.I7S.S_DistL.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Definition L_CL_LOOP : Z := 88768.
Definition L_CL_DLOOP : Z := 88804.
Definition L_CL_RES : Z := 88884.
Definition L_CL_P17 : Z := 88968.
Definition L_CL_X17 : Z := 89140.
Definition L_CL_P16 : Z := 89028.
Definition L_CL_X16 : Z := 89176.
Definition L_CL_P18 : Z := 89088.
Definition L_CL_X18 : Z := 89236.
Definition L_CL_CHK : Z := 89264.
Definition L_CL_FILL : Z := 89276.
Definition L_CL_FILLX : Z := 89300.
Definition L_CL_NEXT : Z := 89308.
Definition L_LVX_CL : Z := 93644.
Definition L_LEAVE_A7 : Z := 93736.
Definition L_BADREP0 : Z := 93572.
Definition L_BADREP : Z := 93488.

Lemma ctab_bits : forall cf lb nx i,
  tab_ok CODES (rdc cf (CDyn 0)) lb nx = true -> 0 <= i < 2 ^ lb -> 1 <= code_bits (cf i) <= lb /\ 2 ^ lb <= nx.
Proof.
  intros cf lb nx i T Hi. pose proof (tab_root_entry CODES (rdc cf (CDyn 0)) lb nx i T Hi) as (X & _ & Y & _).
  unfold rdc in X. rewrite Z.add_0_l in X. split; [exact X | exact Y].
Qed.
Lemma zext32_shift31 : forall x, 0 <= x < 4294967296 ->
  Z.shiftr (Z.shiftl x 32 mod 18446744073709551616) (31 mod 64) = 2 * x.
Proof.
  intros x Hx. change (31 mod 64) with 31. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  rewrite Z.mod_small by (change (2 ^ 32) with 4294967296; lia).
  change (2 ^ 32) with (2 * 2 ^ 31). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.
Lemma land3_range : forall x, 0 <= Z.land x 3 < 4.
Proof. intros. apply land_ones_range with (k := 2). lia_std. Qed.
Lemma land7_range' : forall x, 0 <= Z.land x 7 < 8.
Proof. intros. apply land_ones_range with (k := 3). lia_std. Qed.
Lemma land127_range : forall x, 0 <= Z.land x 127 < 128.
Proof. intros. apply land_ones_range with (k := 7). lia_std. Qed.

Definition KS_CP : list positive := [2; 3; 4; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 20; 21; 22; 23; 25; 26; 30; 32]%positive.
Definition KS_CD : list positive := [2; 3; 4; 5; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 20; 21; 22; 23; 25; 26; 27; 32]%positive.
Definition KS_CF : list positive := [2; 3; 4; 5; 7; 8; 9; 10; 11; 12; 13; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 32]%positive.
Definition KS_CX : list positive := [2; 3; 4; 5; 6; 8; 9; 11; 12; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 26; 27; 29; 30; 32]%positive.
End FXG.
Ltac keptc_closeC := cbv [keptc KS_CP KS_CD KS_CF KS_CX]; split_conj; try exact I; zreg.
Ltac keptc_chainC HK := cbv [keptc KS_CP KS_CD KS_CF KS_CX] in HK |- *; destr_conj HK; split_conj; try exact I;
  cbv [zget_l] in *; cbn [alookup Pos.eqb] in *; first [assumption | reflexivity].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Lemma cl_pull : forall (N : nat) (pc pcx : Z) Rb l M MD T (q n need c0 b0 ci B H : Z) (fin : Z -> Z),
  ((pc = L_CL_P17 /\ pcx = L_CL_X17) \/ (pc = L_CL_P16 /\ pcx = L_CL_X16) \/ (pc = L_CL_P18 /\ pcx = L_CL_X18)) ->
  m_halted MD = None ->
  zget_l Rb l kS2 = n - ci -> zget_l Rb l kS11 = q + ci -> zget_l Rb l kT2 = B -> zget_l Rb l kA7 = B ->
  zget_l Rb l kT1 = need -> zget_l Rb l kS7 = H ->
  n - ci < Z.of_nat N -> 0 <= c0 -> c0 <= ci -> ci <= n -> 0 <= b0 -> B = b0 + 8 * (ci - c0) ->
  B < need -> need <= 22 -> 0 <= H -> H < 2 ^ B -> B <= 8 * ci ->
  1 <= q -> n < 67108864 -> q + n <= 140737488355328 ->
  mem_arr 1 R_segs M q n fin -> (forall i, 0 <= i < n -> 0 <= fin i < 256) ->
  (forall R' (H' : Z),
     zget R' kS7 = H' -> zget R' kS2 = 0 -> zget R' kS11 = q + n -> zget R' kA7 = b0 + 8 * (n - c0) ->
     0 <= H' -> H' < 2 ^ (b0 + 8 * (n - c0)) -> b0 + 8 * (n - c0) < need -> b0 + 8 * (n - c0) <= 8 * n ->
     keptc Rb l R' KS_CP ->
     realizes R_segs (zcfg R_segs L_LEAVE_A7 (zupd R' []) M MD) T) ->
  (forall R' (ci' B' H' : Z),
     zget R' kS2 = n - ci' -> zget R' kS11 = q + ci' -> zget R' kS10 = q + ci' -> zget R' kA7 = B' -> zget R' kT2 = B' -> zget R' kS7 = H' ->
     ci < ci' -> ci' <= n -> B' = b0 + 8 * (ci' - c0) -> need <= B' -> B' <= 29 ->
     0 <= H' -> H' < 2 ^ B' -> B' <= 8 * ci' ->
     keptc Rb l R' KS_CP ->
     realizes R_segs (zcfg R_segs pcx (zupd R' []) M MD) T) ->
  realizes R_segs (zcfg R_segs pc (zupd Rb l) M MD) T.
Proof.
  induction N as [|N IH]; intros pc pcx Rb l M MD T q n need c0 b0 ci B H fin Hpc Hh Ls8 Ls10 Lt2 La7 Lt1 Ls7
    HN Hc0 Hc1 Hc2 Hb0 HB Hlt Hneed HH1 HH2 HBc Hq1 Hn26 Hq2 Hin Rfin KX KD; [lia|].
  zkeys. unfold L_CL_P17, L_CL_X17, L_CL_P16, L_CL_X16, L_CL_P18, L_CL_X18, L_LEAVE_A7 in *. pose proof two64_eq as TW64.
  pose proof (pow2_48 B ltac:(lia)) as HPB. pose proof (pow2_48 (B + 8) ltac:(lia)) as HPB8.
  destruct Hpc as [[-> ->] | [[-> ->] | [-> ->]]]; (
    destruct (Z.eq_dec (n - ci) 0) as [Hz | Hnz];
    [ zbr Rfd false; zstep Rfd;
      lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KX Rx H) end; try zreg; try lia;
      [ replace (b0 + 8 * (n - c0)) with B by lia; lia | keptc_closeC ]
    | zbr Rfd true;
      pose proof (Rfin ci ltac:(lia)) as Rb1;
      tld1 Hin ci Rfin;
      tstep1 Rfd;
      zstep Rfd;
      zstep Rfd;
      zsetreg (fin ci * 2 ^ B) ltac:(symmetry; apply shl_byte; lia);
      pose proof (hold_pull1 H B (fin ci) ltac:(lia) ltac:(lia) Rb1) as [Hp0 Hp1]; rewrite pow2_add8 in Hp1 by lia;
      zstep Rfd;
      zstep Rfd;
      zsetreg (H + fin ci * 2 ^ B) ltac:(lia);
      assert (HH' : 0 <= H + fin ci * 2 ^ B < 2 ^ (B + 8)) by (rewrite pow2_add8 by lia; lia);
      zstep Rfd;
      zstep Rfd;
      destruct (Z_lt_dec (B + 8) need) as [Hmore | Hdone];
      [ zbr Rfd true;
        lazymatch goal with |- realizes _ (zcfg _ _ (zupd ?Rx ?lx) ?Mx ?MDx) ?Tx =>
          eapply (IH _ _ Rx lx Mx MDx Tx q n need c0 b0 (ci + 1) (B + 8) (H + fin ci * 2 ^ B) fin) end;
        [ first [left; split; reflexivity | right; left; split; reflexivity | right; right; split; reflexivity] | ..];
        try zreg; try lia; try eassumption;
        intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? HK; eapply KD; try eassumption; try lia; keptc_chainC HK
      | zbr Rfd false;
        zstep Rfd;
        lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KD Rx (ci + 1) (B + 8) (H + fin ci * 2 ^ B)) end;
        try zreg; try lia; keptc_closeC ] ]).
Qed.

Lemma cl_decode : forall (N : nat) Rb l M MD T (u p q n lb lm nx c0 b0 ci B H : Z) (fin cf : Z -> Z),
  m_halted MD = None ->
  zget_l Rb l kSP = u + -224 -> zget_l Rb l kS9 = 67008 -> zget_l Rb l kA5 = p + 1384 -> zget_l Rb l kA6 = lm ->
  zget_l Rb l kT5 = q + ci -> zget_l Rb l kS11 = q + ci -> zget_l Rb l kS2 = n - ci ->
  zget_l Rb l kT4 = B -> zget_l Rb l kA7 = B -> zget_l Rb l kS7 = H ->
  n - ci < Z.of_nat N -> 0 <= c0 -> c0 <= ci -> ci <= n -> 0 <= b0 -> B = b0 + 8 * (ci - c0) ->
  B < code_bits (cf (Z.land lm H)) -> 0 <= H -> H < 2 ^ B -> B <= 8 * ci ->
  lm = 2 ^ lb - 1 -> 1 <= lb -> lb <= 15 -> 0 <= nx -> nx <= 1444 -> tab_ok CODES (rdc cf (CDyn 0)) lb nx = true ->
  1 <= q -> n < 67108864 -> q + n <= 140737488355328 -> 0 < p -> p + 7176 <= 140737488355328 ->
  p + 8200 <= u -> u + 208 <= 140737488355328 ->
  mem_arr 1 R_segs M q n fin -> (forall i, 0 <= i < n -> 0 <= fin i < 256) ->
  mem_arr 4 R_segs M (p + 1384) 1444 cf ->
  (forall R' (H' : Z),
     zget R' kS7 = H' -> zget R' kS2 = 0 ->
     0 <= H' -> H' < 2 ^ (b0 + 8 * (n - c0)) -> b0 + 8 * (n - c0) <= 22 -> b0 + 8 * (n - c0) <= 8 * n ->
     keptc Rb l R' KS_CD ->
     realizes R_segs (zcfg R_segs L_LVX_CL (zupd R' []) M MD) T) ->
  (forall R' (ci' B' H' : Z),
     zget R' kS11 = q + ci' -> zget R' kS2 = n - ci' -> zget R' kA7 = B' -> zget R' kS7 = H' ->
     zget R' kT0 = code_bits (cf (Z.land lm H')) -> zget R' kT3 = Z.land lm H' -> zget R' kT4 = 30 -> zget R' kS9 = 67008 ->
     ci < ci' -> ci' <= n -> B' = b0 + 8 * (ci' - c0) -> code_bits (cf (Z.land lm H')) <= B' -> B' <= 22 ->
     0 <= H' -> H' < 2 ^ B' -> B' <= 8 * ci' ->
     keptc Rb l R' KS_CD ->
     realizes R_segs (zcfg R_segs L_CL_RES (zupd R' []) M MD) T) ->
  realizes R_segs (zcfg R_segs L_CL_DLOOP (zupd Rb l) M MD) T.
Proof.
  induction N as [|N IH]; intros Rb l M MD T u p q n lb lm nx c0 b0 ci B H fin cf Hh Lsp Ls8j La5 La6 Lt5 Ls10 Ls8 Lt4 La7 Ls7
    HN Hc0 Hc1 Hc2 Hb0 HB Hlt HH1 HH2 HBc Hdm Hlb1 Hlb2 Hnx1 Hnx2 TOK Hq1 Hn26 Hq2 Hp1 Hp2 Hu1 Hu2 Hin Rfin Hcodes KX KD; [lia|].
  zkeys. unfold L_CL_DLOOP, L_CL_RES, L_LVX_CL in *. pose proof two64_eq as TW64.
  pose proof (pow2_15 lb ltac:(lia)) as HPlb.
  pose proof (land_mask_l H lb ltac:(lia)) as Ri0. rewrite <- Hdm in Ri0.
  pose proof (ctab_bits cf lb nx (Z.land lm H) TOK ltac:(rewrite Hdm; apply land_mask_l; lia)) as [Hbits0 Hpow].
  assert (HB14 : B <= 14) by lia.
  pose proof (pow2_48 B ltac:(lia)) as HPB.
  destruct (Z.eq_dec (n - ci) 0) as [Hz | Hnz].
  { zbr Rfd false.
    zstep Rfd.
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KX Rx H) end; try zreg; try lia.
    all: first [replace (b0 + 8 * (n - c0)) with B by lia; lia | keptc_closeC]. }
  zbr Rfd true.
  pose proof (Rfin ci ltac:(lia)) as Rb1.
  tld1 Hin ci Rfin.
  zstep Rfd.
  zsetreg (fin ci * 2 ^ B) ltac:(symmetry; apply shl_byte; lia).
  pose proof (hold_pull1 H B (fin ci) ltac:(lia) ltac:(lia) Rb1) as [Hp0 Hp1']. rewrite pow2_add8 in Hp1' by lia.
  zstep Rfd.
  zsetreg (H + fin ci * 2 ^ B) ltac:(lia).
  set (H' := H + fin ci * 2 ^ B) in *.
  assert (HH' : 0 <= H' < 2 ^ (B + 8)) by (rewrite pow2_add8 by lia; lia). clearbody H'. clear Hp0 Hp1'.
  zstep Rfd.
  pose proof (land_mask_l H' lb ltac:(lia)) as Ri1. rewrite <- Hdm in Ri1.
  pose proof (ctab_bits cf lb nx (Z.land lm H') TOK ltac:(rewrite Hdm; apply land_mask_l; lia)) as [Hbits1 _].
  zstep Rfd.
  zsetreg (4 * Z.land lm H') ltac:(symmetry; apply shiftl_2).
  zstep Rfd.
  tld4_bits Hcodes (Z.land lm H').
  tstep1 Rfd.
  zstep Rfd.
  zstep Rfd.
  tstep1 Rfd.
  zstep Rfd.
  pose proof (pow2_48 (B + 8) ltac:(lia)) as HPB8.
  destruct (Z_lt_dec (B + 8) (code_bits (cf (Z.land lm H')))) as [Hmore | Hdone].
  - zbr Rfd true.
    lazymatch goal with |- realizes _ (zcfg _ _ (zupd ?Rx ?lx) ?Mx _) _ =>
      eapply (IH Rx lx Mx MD T u p q n lb lm nx c0 b0 (ci + 1) (B + 8) H' fin cf Hh) end;
      try zreg; try lia; try eassumption.
    intros R' ci' B' H'' G27 G25 G18 G24 G6 G29 G30 G31 X1 X2 X3 X4 X5 X6 X7 X8 HK.
    eapply (KD R' ci' B' H''); try assumption; try lia. all: keptc_chainC HK.
  - zbr Rfd false.
    zstep Rfd.
    zstep Rfd.
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KD Rx (ci + 1) (B + 8) H') end;
      try zreg; try lia.
    all: keptc_closeC.
Qed.

Lemma stub_CL : forall Rb l M MD T (q n c0 b0 u rv : Z),
  m_halted MD = None ->
  zget_l Rb l kT1 = n - c0 -> zget_l Rb l kT2 = q + c0 -> zget_l Rb l kS8 = b0 -> zget_l Rb l kSP = u + -224 ->
  0 <= n - c0 -> n - c0 < 4294967296 -> mem_u64 R_segs M (u + -160) rv ->
  (forall R', zget R' kS8 = b0 + 8 * (n - c0) -> zget R' kS11 = q + n ->
     keptc Rb l R' KS_CX -> realizes R_segs (zcfg R_segs L_LEAVE_LD (zupd R' []) M MD) T) ->
  realizes R_segs (zcfg R_segs L_LVX_CL (zupd Rb l) M MD) T.
Proof.
  intros Rb l M MD T q n c0 b0 u rv Hh Lt1 Lt2 Ls0 Lsp H1 H2 Hrv K.
  zkeys. unfold L_LVX_CL, L_LEAVE_LD in *.
  zstep Rfd.
  zsetreg (8 * (n - c0)) ltac:(symmetry; apply shiftl_3).
  zstep Rfd.
  zstep Rfd.
  zstep Rfd. zext32.
  zstep Rfd.
  zstep Rfd.
  lazymatch goal with |- realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K Rx) end; try zreg. keptc_closeC.
Qed.

End FXG.
Ltac zside1c := first [reflexivity | exact I | zlia].
Ltac tstore_arrPc fd Ha i HP HPres :=
  lazymatch type of Ha with
  | mem_arr ?k ?segs ?M ?base ?n ?f =>
      let pc := zpc in
      fd pc ltac:(fun F E D =>
        lazymatch type of D with
        | decode_any _ = Some (Store SZ1 _ _ _, _) =>
            eapply zu_sb; [exact F | exact E | exact D | zhalted | znorm; reflexivity | znorm; zstore_ok_solve |]; znorm
        | decode_any _ = Some (Store SZ2 _ _ _, _) =>
            eapply zu_sh; [exact F | exact E | exact D | zhalted | znorm; reflexivity | znorm; zstore_ok_solve |]; znorm
        | decode_any _ = Some (Store SZ4 _ _ _, _) =>
            eapply zu_sw; [exact F | exact E | exact D | zhalted | znorm; reflexivity | znorm; zstore_ok_solve |]; znorm
        end);
      lazymatch goal with
      | |- realizes _ (zcfg _ _ _ (wbytes M (w64 ?a) (Z_to_le_bytes ?kk ?v)) _) _ =>
          apply (mem_arr_upd segs k M base n f a i v) in Ha; [| zlia | zlia];
          (let kn := eval cbv in (Z.to_nat k) in change (Z.to_nat k) with kn in Ha);
          (let HP' := fresh in pose proof (HPres M a v HP ltac:(zside1c) ltac:(zside1c)) as HP'; clear HP; rename HP' into HP);
          repeat match goal with
          | H : mem_arr ?k' segs M ?base' ?n' ?f' |- _ =>
              first [ apply (mem_arr_frame segs k' M base' n' f' a (Z_to_le_bytes kk v)) in H; [|unfold zdisj; zlen_norm; zlia]
                    | idtac "tstore_arrPc: mem_arr fact dropped at array store" a; clear H ]
          end;
          zmem_post
      end
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
End FXG.
Ltac tstorePc fd HP HPres :=
  let pc := zpc in
  fd pc ltac:(fun F E D =>
    lazymatch type of D with
    | decode_any _ = Some (Store SZ2 _ _ _, _) =>
        eapply zu_sh; [exact F | exact E | exact D | zhalted | znorm; reflexivity | znorm; zstore_ok_solve |]; znorm
    | decode_any _ = Some (Store SZ4 _ _ _, _) =>
        eapply zu_sw; [exact F | exact E | exact D | zhalted | znorm; reflexivity | znorm; zstore_ok_solve |]; znorm
    | decode_any _ = Some (Store SZ8 _ _ _, _) =>
        eapply zu_sd; [exact F | exact E | exact D | zhalted | znorm; reflexivity | znorm; zstore_ok_solve |]; znorm
    end);
  lazymatch goal with
  | |- realizes _ (zcfg _ _ _ (wbytes ?M (w64 ?a) (Z_to_le_bytes ?kk ?v)) _) _ =>
      (let HP' := fresh in pose proof (HPres M a v HP ltac:(zside1c) ltac:(zside1c)) as HP'; clear HP; rename HP' into HP);
      zmem_post_arr; zmem_post
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Lemma cl_fill : forall (N : nat) (P : mem -> Prop) Rb l M MD T (u p q n j je len : Z) (fin cf lf : Z -> Z),
  m_halted MD = None ->
  zget_l Rb l kA3 = j -> zget_l Rb l kA7 = je -> zget_l Rb l kT1 = len -> zget_l Rb l kS6 = p + 168 ->
  je - j <= Z.of_nat N -> 0 <= j -> j < je -> je <= 320 -> 0 <= len -> len < 65536 ->
  0 < p -> p + 7176 <= 140737488355328 -> 1 <= q -> 0 <= n -> q + n <= 140737488355328 -> p + 8200 <= u -> u + 208 <= 140737488355328 ->
  ZSEP (p + 7176 <= q \/ q + n <= p) ->
  mem_wr R_segs M p 7176 ->
  mem_arr 1 R_segs M q n fin -> mem_arr 4 R_segs M (p + 1384) 1444 cf -> mem_arr 2 R_segs M (p + 168) 320 lf ->
  P M ->
  (forall M' (a v : Z), P M' -> p + 168 <= a -> a + 2 <= p + 808 -> P (wbytes M' (w64 a) (Z_to_le_bytes 2 v))) ->
  (forall R' M' (lf' : Z -> Z),
     zget R' kA3 = je ->
     mem_wr R_segs M' p 7176 -> mem_arr 1 R_segs M' q n fin -> mem_arr 4 R_segs M' (p + 1384) 1444 cf ->
     mem_arr 2 R_segs M' (p + 168) 320 lf' -> P M' ->
     (forall i, 0 <= i < 320 -> j <= i < je -> lf' i = len) ->
     (forall i, 0 <= i < 320 -> ~ (j <= i < je) -> lf' i = lf i) ->
     keptc Rb l R' KS_CF ->
     realizes R_segs (zcfg R_segs L_CL_FILLX (zupd R' []) M' MD) T) ->
  realizes R_segs (zcfg R_segs L_CL_FILL (zupd Rb l) M MD) T.
Proof.
  induction N as [|N IH]; intros P Rb l M MD T u p q n j je len fin cf lf Hh La3 La7 Lt1 Lra
    HN Hj0 Hj1 Hje Hl0 Hl1 Hp1 Hp2 Hq1 Hn0 Hq2 Hu1 Hu2 SPQ Wp Hin Hcodes Hlens HP HPb KD; [lia|].
  zkeys. unfold L_CL_FILL, L_CL_FILLX in *. pose proof two64_eq as TW64.
  zstep Rfd.
  tstep1 Rfd.
  zstep Rfd.
  zsetreg (2 * j) ltac:(symmetry; apply zext32_shift31; lia).
  zstep Rfd.
  tstore_arrPc Rfd Hlens j HP HPb.
  destruct (Z.eq_dec (j + 1) je) as [Hlast | Hmore].
  - zbr Rfd false.
    lazymatch goal with |- realizes _ (zcfg _ _ ?Rx ?Mx _) _ => eapply (KD Rx Mx (zfupd lf j len)) end;
      try zreg; try eassumption.
    all: first [ intros i Hi Hij; unfold zfupd; destruct (Z.eqb_spec i j); first [reflexivity | lia] | keptc_closeC ].
  - zbr Rfd true.
    lazymatch goal with |- realizes _ (zcfg _ _ (zupd ?Rx ?lx) ?Mx _) _ =>
      eapply (IH P Rx lx Mx MD T u p q n (j + 1) je len fin cf _ Hh) end;
      try zreg; try lia; try eassumption.
    intros R' M' lf' G14 W' Hin' Hcodes' Hlens' HP' Hin_ Hout_ HK.
    eapply (KD R' M' lf'); try eassumption.
    all: first [ intros i Hi Hij;
                 first [ destruct (Z.eq_dec i j) as [-> | Hne];
                         [ rewrite Hout_ by lia; unfold zfupd; rewrite Z.eqb_refl; reflexivity | apply Hin_; lia ]
                       | rewrite Hout_ by lia; unfold zfupd; destruct (Z.eqb_spec i j); [lia | reflexivity] ]
               | keptc_chainC HK ].
Qed.
End FXG.
End S_CodelensL.

Module S_Head.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IConj.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Import StoreOkAnd2More.StoreOk.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.ShapeAlg.
Import BaseAndClDefs.SBase S_TypeAndS_StoredA.S_Type
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.I7S.S_HeadA.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Definition L_HEAD_LOOP : Z := 87160.
Definition L_HEAD_BODY : Z := 89608.
Definition L_HEAD_WERR : Z := 93424.
Definition L_HEAD_FIN : Z := 93588.

End FXG.
Ltac zbr_hyp_with bv F E D :=
  eapply (zu_branch_b bv); [zexact F | zexact E | zexact D | zhalted | znorm; first [assumption | zcond_tac] | ];
  zcbv_iota; znorm.
Tactic Notation "zbrH" tactic0(fd) constr(bv) :=
  let pc := zpc in fd pc ltac:(fun F E D => zbr_hyp_with bv F E D).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Definition fp_head (u p : Z) : list (Z * Z) := [(p + 8, 4); (p + 28, 20); (u + 48, 8); (u + 96, 8)].

Section WITH_ADLER_NULL.
Hypothesis ADLN : adler32_null_spec_s.

Lemma head_main : forall cx fin MD T M0 Rb l M st lf cf (cin1 hold1 bits1 : Z),
  ctx_ok ROMHI_S cx -> m_halted MD = None -> (forall i, 0 <= i < c_n cx -> 0 <= fin i < 256) ->
  t_mode st = HEAD -> sinv cx st lf cf ->
  zget_l Rb l kSP = c_u cx + -224 -> zget_l Rb l kGP = c_K cx kGP -> zget_l Rb l kTP = c_K cx kTP ->
  zget_l Rb l kS0 = c_p cx -> zget_l Rb l kA0 = c_u cx -> zget_l Rb l kA1 = 0 ->
  zget_l Rb l kS6 = c_p cx + 168 -> zget_l Rb l kT6 = -16180 -> zget_l Rb l kT4 = 30 -> zget_l Rb l kS9 = JTAB_ADDR ->
  zget_l Rb l kS4 = 16209 -> zget_l Rb l kA2 = 5 ->
  zget_l Rb l kS2 = c_n cx - cin1 -> zget_l Rb l kS3 = c_ob cx + t_cout st -> zget_l Rb l kRA = c_osz cx - t_cout st ->
  zget_l Rb l kS11 = c_q cx + cin1 -> zget_l Rb l kS10 = c_q cx + cin1 ->
  zget_l Rb l kS7 = hold1 -> zget_l Rb l kS8 = bits1 ->
  t_cin st <= cin1 <= c_n cx -> 16 <= bits1 <= 40 -> 0 <= hold1 < 2 ^ bits1 -> bits1 <= 8 * cin1 ->
  8 * (c_n cx - cin1) + bits1 = 8 * (c_n cx - t_cin st) + t_bits st ->
  k_mem cx fin M0 st lf cf M ->
  KALL cx fin MD T M0 (meas cx st) ->
  realizes R_segs (zcfg R_segs L_HEAD_BODY (zupd Rb l) M MD) T.
Proof.
  intros cx fin MD T M0 Rb l M st lf cf cin1 hold1 bits1 CX Hh Hfin Hm SI
         LSP LGP LTP L9 LA0 LA1 LRA LT6 LT4 LT5 L5 LA2 L8 L3 L2 L10 L11 L7 L0 Hc1 Hb1 Hh1 Hbc1 HW1 KM K.
  pose proof CX as CX0. pose proof SI as SI0. pose proof KM as KM0.
  open_K K. open_kmem KM. open_std STD. destruct SAT as [Hmode SREST].
  pose proof SI as SI'. dand SI' as (RNG_ & _ & PROG_ & _).
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc]. open_cx CX.
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  cbn [t_mode t_flags t_cin t_cout t_hold t_bits t_out] in *. subst mode. icx_cbn.
  unfold RNG in RNG_. icx_cbn. cbv [N_CODES N_LENS] in RNG_. destr_conj RNG_.
  pose proof (proj1 PROG_) as PG1. pose proof (proj1 (proj2 PROG_)) as PG2. clear PROG_. unfold Wm in PG1, PG2. icx_cbn.
  pose proof (hold_u64 hold1 bits1 ltac:(lia) ltac:(lia)) as Hh64.
  pose proof CST as CST'. unfold i_cst in CST'. icx_cbn. dand CST' as (_ & _ & _ & _ & H48 & H56 & _).
  pose proof FRM as FRM'. unfold i_frame in FRM'. icx_cbn.
  dand FRM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q104 & Q96 & _ & Q72 & _).
  pose proof (rom_mod31_u64 M ROM) as H31.
  pose proof SREST as SR'. unfold st_rest in SR'. icx_cbn. dand SR' as (_ & H24 & _).
  clear ROM Wob Ww FRM CST HK Hmode SREST SRET SOUT Hlens Hcodes Hin.
  zkeysb. unfold L_HEAD_BODY, L_HEAD_WERR, L_HEAD_FIN, L_BADMSG_S11 in *.
  pose proof two64_eq as TW64.
  fp_frame_from HP0.
  pose proof (mpostL_stable R_segs M (fp_head u p) ltac:(unfold fp_head; ranges_ok_tac)) as HSTh.
  assert (HAGh : framed (fun X => mpostL R_segs M X (fp_head u p)) M) by (apply mpostL_refl).
  unfold fp_head in HSTh, HAGh.
  assert (EXIT : forall (ra1 : bool) RX Mq m' flags' hold' bits',
    sinv (ICX u p q n ob osz w cin0 cout0 W0 K0 zc)
         (hd_st (IST HEAD last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                m' flags' cin1 hold' bits') lf cf ->
    meas (ICX u p q n ob osz w cin0 cout0 W0 K0 zc)
         (hd_st (IST HEAD last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                m' flags' cin1 hold' bits') <
    meas (ICX u p q n ob osz w cin0 cout0 W0 K0 zc)
         (IST HEAD last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) ->
    zget RX kSP = u + -224 -> zget RX kGP = K0 kGP -> zget RX kTP = K0 kTP -> zget RX kS0 = p ->
    zget RX kA0 = u -> zget RX kS4 = 16209 -> zget RX kS10 = q + cin1 -> zget RX kS2 = n - cin1 ->
    zget RX kS3 = ob + cout -> zget RX kS1 = osz - cout -> zget RX kS7 = hold' -> zget RX kS8 = bits' ->
    zget RX kS6 = p + 168 -> zget RX kS9 = 67008 -> (ra1 = true -> zget RX kA1 = 0) ->
    mem_u32 R_segs Mq (p + 8) m' -> mem_u32 R_segs Mq (p + 28) flags' ->
    mpostL R_segs M Mq [(p + 8, 4); (p + 28, 20); (u + 48, 8); (u + 96, 8)] ->
    realizes R_segs (zcfg R_segs (if ra1 then L_RELOAD_RA else L_RELOAD_A1) (zupd RX []) Mq MD) T).
  { intros ra1 RX Mq m' flags' hold' bits' SI1 MB1 E3 E4 E5 E26 E11 E22 E28 E25 E20 E19 E24 E9 E21 E27 EA1 Hm8 Hf24 HPq.
    clear HST HAG Wstk Wp HSTh HAGh H48 H56 H31 Q104 Q96 Q72 H24.
    open_kmem KM0. open_std STD. destruct SAT as [Hmode SREST]. clear Hmode.
    unfold st_rest in SREST. icx_cbn.
    dand SREST as (H12 & _ & H64 & H68 & H92 & H96 & H100 & H104 & H112 & H120 & H124 & H128 & H132 & H136 & H140 & H144).
    fp_frame_from HP0.
    cbv [N_LENS N_CODES] in Hlens, Hcodes.
    zreattachL HPq.
    destruct ra1;
      [ change (if true then L_RELOAD_RA else L_RELOAD_A1) with L_RELOAD_RA;
        eapply (KRRA RX Mq (hd_st (IST HEAD last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                              m' flags' cin1 hold' bits') lf cf SI1 MB1)
      | change (if false then L_RELOAD_RA else L_RELOAD_A1) with L_RELOAD_A1;
        eapply (KRA1 RX Mq (hd_st (IST HEAD last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                              m' flags' cin1 hold' bits') lf cf SI1 MB1) ].
    1,3: unfold s_regs_reload, hd_st; icx_cbn; zkeys; split_conj; first [assumption | intros; discriminate | solve [intros _; apply EA1; reflexivity] | zreg].
    all: unfold k_mem; split_conj;
      [ close_std
      | unfold st_at, st_rest, hd_st; icx_cbn; split_conj; assumption
      | unfold s_ret, hd_st in *; icx_cbn; assumption | unfold s_out, hd_st in *; icx_cbn; assumption
      | assumption | assumption | exact HAG ]. }
  zstep Rfd. zlit.
  zbr Rfd true.
  tstep1 Rfd.
  zbr Rfd true.
  zstep Rfd. zlit.
  zbr Rfd false.
  zstep Rfd.
  zstep Rfd.
  zstep Rfd.
  zstep Rfd. zlit.
  zstep Rfd.
  zstep Rfd. zlit.
  tstep1 Rfd.
  zstep Rfd.
  zstep Rfd. zlit.
  zstep Rfd. zlit.
  zstep Rfd.
  zgenreg pr.
  clear H31 H48.
  destruct (zcond BC_LTU pr 595056260442243601) eqn:Hc31.
  2: {
    zbrH Rfd false.
    zstep Rfd. zstep Rfd. zlit.
    zstep Rfd.
    pose proof (sinv_hd _ _ lf cf BAD flags cin1 hold1 bits1 SI0 eq_refl ltac:((first [solve [zkeep_section; tauto] | tauto])) ltac:(left; reflexivity) ltac:(intros _; right; reflexivity)
                  ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(cbn; lia)) as SI1.
    pose proof (meas_hd (ICX u p q n ob osz w cin0 cout0 W0 K0 zc)
                  (IST HEAD last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                  BAD flags cin1 hold1 bits1 ltac:(right; split; [cbn; lia | vm_compute; reflexivity])) as MB1.
    clear HSTh HAGh H56 Q104 Q96 Q72 H24 EXIT. open_kmem KM0. destruct SAT as [Hmode SREST].
    lazymatch goal with |- realizes _ (zcfg _ _ ?R' ?Mx _) _ =>
      eapply (KB11 R' Mx (hd_st (IST HEAD last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                                  HEAD flags cin1 hold1 bits1) lf cf SI1 MB1) end.
    - unfold s_regs_disp, s_fix, s_vars, hd_st; icx_cbn; zkeys; split_conj; zreg.
    - lazymatch goal with |- 0 <= ?x < _ => assert (EA2 : x = 66636) by zreg; rewrite EA2 end. lia.
    - unfold k_mem, hd_st; icx_cbn; split_conj;
        [ exact STD | split; [exact Hmode | exact SREST] | exact SRET | exact SOUT | exact Hlens | exact Hcodes | exact HP0 ]. }
  zbrH Rfd true.
  zstep Rfd.
  zstep Rfd.
  zgenreg mth.
  zstep Rfd.
  destruct (zcond BC_NE mth 8) eqn:Hcm.
  {
    zbrH Rfd true.
    clear H56.
    zstep Rfd. zstep Rfd. zlit.
    tstep1 Rfd.
    tstep1 Rfd.
    tstep1 Rfd.
    tstep1 Rfd.
    zstep Rfd.
    pose proof (sinv_hd _ _ lf cf BAD flags cin1 hold1 bits1 SI0 eq_refl ltac:((first [solve [zkeep_section; tauto] | tauto])) ltac:(left; reflexivity) ltac:(intros _; right; reflexivity)
                  ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(cbn; lia)) as SI1.
    pose proof (meas_hd (ICX u p q n ob osz w cin0 cout0 W0 K0 zc)
                  (IST HEAD last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                  BAD flags cin1 hold1 bits1 ltac:(right; split; [cbn; lia | vm_compute; reflexivity])) as MB1.
    lazymatch goal with |- realizes _ (zcfg _ _ ?RX ?Mx _) _ => apply (EXIT false RX Mx BAD flags hold1 bits1 SI1 MB1) end;
      first [zreg | assumption | intros; discriminate | exact HAGh]. }
  zbrH Rfd false.                     (* bne a0,a1: the method is 8 *)
  (* 1.4: len = BITS(4) + 8 is checked against 15 first, then against wbits only when wbits != 0, and wbits is set to
     len only when it was 0 (1.3.1 set it before the check). Here wbits = 15, so the state is as at 1.3.1; only the
     instruction order moved. *)
  zstep Rfd.                          (* srli a1,s7,4 *)
  zsetreg (Z.shiftr hold1 4) ltac:(rewrite (Z.mod_small hold1) by lia; reflexivity).
  zstep Rfd.                          (* andi a0,a1,15 *)
  zgenreg len4.
  zstep Rfd.                          (* li a2,7 *)
  pose proof (shiftr_lt_pow2 hold1 bits1 4 ltac:(lia) Hh1) as Hsh4.
  lazymatch goal with |- realizes _ (zcfg _ _ _ ?Mc _) _ =>
  assert (WERR : forall RW,
    zget RW kSP = u + -224 -> zget RW kGP = K0 kGP -> zget RW kTP = K0 kTP -> zget RW kS0 = p ->
    zget RW kS4 = 16209 -> zget RW kS2 = n - cin1 -> zget RW kS3 = ob + cout -> zget RW kS1 = osz - cout ->
    zget RW kS10 = q + cin1 -> zget RW kS8 = bits1 -> zget RW kA1 = Z.shiftr hold1 4 ->
    zget RW kS6 = p + 168 -> zget RW kS9 = 67008 ->
    realizes R_segs (zcfg R_segs L_HEAD_WERR (zupd RW []) Mc MD) T) end.
  { intros RW. intros. unfold L_HEAD_WERR. zkeys. clear H56.
    tstep1 Rfd.                       (* addiw s8,s8,-4 *)
    zstep Rfd. zstep Rfd. zlit.       (* auipc; addi: the message *)
    tstep1 Rfd.                       (* ld a0,96(sp) *)
    tstep1 Rfd.                       (* sd a2,48(a0) *)
    tstep1 Rfd.                       (* ld s4,72(sp) *)
    tstep1 Rfd.                       (* sw s4,8(s0) *)
    zstep Rfd.                        (* mv s7,a1 *)
    zstep Rfd.                        (* j *)
    pose proof (sinv_hd _ _ lf cf BAD flags cin1 (Z.shiftr hold1 4) (bits1 - 4) SI0 eq_refl ltac:((first [solve [zkeep_section; tauto] | tauto])) ltac:(left; reflexivity)
                  ltac:(intros _; right; reflexivity)
                  ltac:(cbn; lia) ltac:(lia) ltac:(exact Hsh4) ltac:(lia) ltac:(cbn; lia)) as SI1.
    pose proof (meas_hd (ICX u p q n ob osz w cin0 cout0 W0 K0 zc)
                  (IST HEAD last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                  BAD flags cin1 (Z.shiftr hold1 4) (bits1 - 4) ltac:(left; cbn; lia)) as MB1.
    lazymatch goal with |- realizes _ (zcfg _ _ ?RX ?Mx _) _ => apply (EXIT false RX Mx BAD flags (Z.shiftr hold1 4) (bits1 - 4) SI1 MB1) end;
      first [zreg | assumption | intros; discriminate | exact HAGh]. }
  destruct (zcond BC_LTU 7 len4) eqn:Hc7.
  { zbrH Rfd true.                    (* bltu a2,a0: len > 15 *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?RW _ _) _ => apply (WERR RW); zreg end. }
  zbrH Rfd false.
  tstep1 Rfd.                         (* lw a3,68(s0): wbits *)
  zstep Rfd.                          (* addi a2,a0,8 *)
  zgenreg lenp8.
  zbr Rfd false.                      (* beqz a3: wbits = 15 *)
  destruct (zcond BC_GEU 15 lenp8) eqn:Hc15.
  2: { zbrH Rfd false.                (* bgeu a3,a2 not taken: len > wbits *)
       lazymatch goal with |- realizes _ (zcfg _ _ ?RW _ _) _ => apply (WERR RW); zreg end. }
  zbrH Rfd true.                      (* bgeu a3,a2 *)
  zbr Rfd true.                       (* bnez a3: wbits kept *)
  clear WERR Hsh4.
  zstep Rfd.                          (* li a1,256 *)
  zstep Rfd.                          (* sllw a0,a1,a0 *)
  zgenreg dmax.
  tstep1 Rfd.                         (* sw zero,28(s0) *)
  tstep1 Rfd.                         (* sw a0,32(s0) *)
  zstep Rfd. zstep Rfd. zstep Rfd.   (* li a0; li a1; li a2 *)
  zstep Rfd.                          (* jal adler32 *)
  lazymatch goal with |- realizes _ (zcfg _ _ (zupd ?R ?lc') ?Mx _) _ =>
    eapply (ADLN R lc' Mx MD T _ Hh) end; [zreg | zreg | zreg | reflexivity |].
  intros R2 E11 E3 E4 E5 E9 E10 E19 E20 E21 E22 E23 E24 E25 E26 E27 E28.
  zimps. zkeys.
  tstep1 Rfd.
  tstep1 Rfd.
  tstep1 Rfd.
  zstep Rfd.
  zgenreg hs.
  zstep Rfd. zlit.
  lazymatch goal with |- realizes _ (zcfg _ _ _ ?Mc _) _ =>
  assert (FIN : forall RF m', (m' = DICTID \/ m' = TYPE) ->
    zget RF kSP = u + -224 -> zget RF kGP = K0 kGP -> zget RF kTP = K0 kTP -> zget RF kS0 = p ->
    zget RF kS4 = 16209 -> zget RF kS2 = n - cin1 -> zget RF kS3 = ob + cout -> zget RF kS1 = osz - cout ->
    zget RF kS10 = q + cin1 -> zget RF kA0 = m' ->
    zget RF kS6 = p + 168 -> zget RF kS9 = 67008 ->
    realizes R_segs (zcfg R_segs L_HEAD_FIN (zupd RF []) Mc MD) T) end.
  { intros RF m' Hm'. intros. unfold L_HEAD_FIN. zkeys.
    assert (Rm' : 0 <= m' < 4294967296) by (destruct Hm' as [-> | ->]; cbv [DICTID TYPE]; lia).
    zstep Rfd. zstep Rfd.
    tstep1 Rfd.
    tstep1 Rfd.
    tstep1 Rfd.
    tstep1 Rfd.
    zstep Rfd.
    pose proof (sinv_hd _ _ lf cf m' 0 cin1 0 0 SI0 eq_refl ltac:(destruct Hm' as [-> | ->]; (first [solve [zkeep_section; tauto] | tauto])) ltac:(right; reflexivity)
                  ltac:(intros E; discriminate E)
                  ltac:(cbn; lia) ltac:(lia) ltac:(cbn; lia) ltac:(lia) ltac:(cbn; lia)) as SI1.
    pose proof (meas_hd (ICX u p q n ob osz w cin0 cout0 W0 K0 zc)
                  (IST HEAD last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                  m' 0 cin1 0 0 ltac:(left; cbn; lia)) as MB1.
    lazymatch goal with |- realizes _ (zcfg _ _ ?RX ?Mx _) _ => apply (EXIT true RX Mx m' 0 0 0 SI1 MB1) end;
      first [zreg | assumption | intros _; zreg | exact HAGh]. }
  destruct (zcond BC_GE hs 0) eqn:Hcs.
  - zbrH Rfd true.
    zstep Rfd. zlit.
    lazymatch goal with |- realizes _ (zcfg _ _ ?RF _ _) _ => apply (FIN RF TYPE); [right; reflexivity | zreg ..] end.
  - zbrH Rfd false.
    zstep Rfd. zlit.
    zstep Rfd.
    lazymatch goal with |- realizes _ (zcfg _ _ ?RF _ _) _ => apply (FIN RF DICTID); [left; reflexivity | zreg ..] end.
Qed.


Lemma head_loop : forall (k : nat) cx fin MD T Rb l M (cinj holdj j : Z),
  m_halted MD = None -> (forall i, 0 <= i < c_n cx -> 0 <= fin i < 256) ->
  ctx_lin ROMHI_S cx ->
  16 - 8 * Z.of_nat k <= j < 24 - 8 * Z.of_nat k -> (1 <= k <= 2)%nat -> 0 <= j ->
  0 <= cinj <= c_n cx -> 0 <= holdj < 2 ^ j -> j <= 8 * cinj ->
  zget_l Rb l kS0 = c_p cx -> zget_l Rb l kS8 = j -> zget_l Rb l kA3 = j ->
  zget_l Rb l kS11 = c_q cx + cinj -> zget_l Rb l kS2 = c_n cx - cinj -> zget_l Rb l kS7 = holdj ->
  mem_arr 1 R_segs M (c_q cx) (c_n cx) fin ->
  (forall R' hold' j',
     zget R' kS11 = c_q cx + c_n cx -> zget R' kS2 = 0 -> zget R' kS7 = hold' -> zget R' kS8 = j' ->
     j' = j + 8 * (c_n cx - cinj) -> 0 <= hold' < 2 ^ j' -> c_n cx - cinj < Z.of_nat k ->
     zget R' kSP = zget_l Rb l kSP -> zget R' kGP = zget_l Rb l kGP -> zget R' kTP = zget_l Rb l kTP ->
     zget R' kS0 = zget_l Rb l kS0 -> zget R' kA0 = zget_l Rb l kA0 -> zget R' kA1 = zget_l Rb l kA1 ->
     zget R' kA2 = zget_l Rb l kA2 ->
     zget R' kS1 = zget_l Rb l kS1 -> zget R' kRA = zget_l Rb l kRA -> zget R' kS3 = zget_l Rb l kS3 ->
     zget R' kS4 = zget_l Rb l kS4 ->
     zget R' kS6 = zget_l Rb l kS6 -> zget R' kT4 = zget_l Rb l kT4 -> zget R' kS9 = zget_l Rb l kS9 -> zget R' kT6 = zget_l Rb l kT6 ->
     realizes R_segs (zcfg R_segs L_LEAVE_LD (zupd R' []) M MD) T) ->
  (forall R' hold' j',
     zget R' kS11 = c_q cx + cinj + Z.of_nat k -> zget R' kS10 = c_q cx + cinj + Z.of_nat k ->
     zget R' kS2 = c_n cx - cinj - Z.of_nat k -> zget R' kS7 = hold' -> zget R' kS8 = j' ->
     j' = j + 8 * Z.of_nat k -> 0 <= hold' < 2 ^ j' -> Z.of_nat k <= c_n cx - cinj ->
     zget R' kSP = zget_l Rb l kSP -> zget R' kGP = zget_l Rb l kGP -> zget R' kTP = zget_l Rb l kTP ->
     zget R' kS0 = zget_l Rb l kS0 -> zget R' kA0 = zget_l Rb l kA0 -> zget R' kA1 = zget_l Rb l kA1 ->
     zget R' kA2 = zget_l Rb l kA2 ->
     zget R' kS1 = zget_l Rb l kS1 -> zget R' kRA = zget_l Rb l kRA -> zget R' kS3 = zget_l Rb l kS3 ->
     zget R' kS4 = zget_l Rb l kS4 ->
     zget R' kS6 = zget_l Rb l kS6 -> zget R' kT4 = zget_l Rb l kT4 -> zget R' kS9 = zget_l Rb l kS9 -> zget R' kT6 = zget_l Rb l kT6 ->
     realizes R_segs (zcfg R_segs L_HEAD_BODY (zupd R' []) M MD) T) ->
  realizes R_segs (zcfg R_segs L_HEAD_LOOP (zupd Rb l) M MD) T.
Proof.
  induction k as [|k IH]; intros cx fin MD T Rb l M cinj holdj j Hh Hfin CXl Hj Hk Hj0 Hc Hhj Hjc L9 L0 LA3 L10 L8 L7 Hin KLV KDN; [lia|].
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc].
  unfold ctx_lin in CXl; icx_cbn; cbv [FRA STATE_SIZE WIN_SIZE ROM_LO_ALL ROMHI_S] in CXl; destr_conj CXl.
  zkeysb. unfold L_HEAD_LOOP, L_HEAD_BODY, L_LEAVE_LD in *. pose proof two64_eq as TW64.
  assert (Hj24 : 2 ^ j <= 2 ^ 23) by (apply Z.pow_le_mono_r; lia). change (2 ^ 23) with 8388608 in Hj24.
  destruct (Z.eq_dec (n - cinj) 0) as [Hv0 | Hv0].
  -
    zbr Rfd false.
    zstep Rfd.
    lazymatch goal with |- realizes _ (zcfg _ _ ?R' _ _) _ => apply (KLV R' holdj j) end; try zreg; try lia.
    all: replace (j + 8 * (n - cinj)) with j by lia; lia.
  - zbr Rfd true.
    pose proof (Hfin cinj ltac:(lia)) as Hb0.
    zstep Rfd.
    tstep1 Rfd.
    tstep1 Rfd.
    zstep Rfd.
    zstep Rfd.
    zstep Rfd.
    zstep Rfd.
    zsetreg (fin cinj * 2 ^ j) ltac:(rewrite (Z.mod_small j) by lia; rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
    zstep Rfd.
    tstep1 Rfd.
    zstep Rfd.
    pose proof (pullbyte_bound holdj j (fin cinj) ltac:(lia) Hhj Hb0) as Hpb.
    destruct k as [|k'].
    +
      zbr Rfd false.
      zstep Rfd.
      lazymatch goal with |- realizes _ (zcfg _ _ ?R' _ _) _ => apply (KDN R' (fin cinj * 2 ^ j + holdj) (j + 8)) end; try zreg; try lia.
    + zbr Rfd true.
      lazymatch goal with |- realizes _ (zcfg _ _ (zupd ?R' ?l') _ _) _ =>
        eapply (IH (ICX u p q n ob osz w cin0 cout0 W0 K0 zc) fin MD T R' l' M (cinj + 1) (fin cinj * 2 ^ j + holdj) (j + 8) Hh Hfin) end;
        [ unfold ctx_lin; icx_cbn; cbv [FRA STATE_SIZE WIN_SIZE ROM_LO_ALL ROMHI_S]; split_conj; assumption || lia
        | lia | lia | lia | icx_cbn; lia | lia | icx_cbn; lia
        | (icx_cbn; zreg) .. | exact Hin | | ].
      * intros R' hold' j'. icx_cbn. intros. eapply KLV; try eassumption; try lia; try zkept.
      * intros R' hold' j'. icx_cbn. intros. eapply KDN; try eassumption; try lia; try zkept.
Qed.

Lemma head_body : forall cx fin MD T M0 Rb l M st lf cf,
  ctx_ok ROMHI_S cx -> m_halted MD = None -> (forall i, 0 <= i < c_n cx -> 0 <= fin i < 256) ->
  t_mode st = HEAD -> sinv cx st lf cf ->
  s_regs_arm cx st Rb l -> k_mem cx fin M0 st lf cf M ->
  KALL cx fin MD T M0 (meas cx st) ->
  realizes R_segs (zcfg R_segs L_HEAD (zupd Rb l) M MD) T.
Proof.
  intros cx fin MD T M0 Rb l M st lf cf CX Hh Hfin Hm SI RE KM K.
  pose proof CX as CX0. pose proof SI as SI0. pose proof KM as KM0. pose proof K as KA0.
  open_K K. open_kmem KM. open_std STD. destruct SAT as [Hmode SREST].
  pose proof SI as SI'. dand SI' as (RNG_ & _ & PROG_ & _).
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc]. pose proof (proj1 CX) as CXl. open_cx CX.
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  cbn [t_mode t_flags] in Hm. subst mode. icx_cbn.
  unfold RNG in RNG_. icx_cbn. cbv [N_CODES N_LENS] in RNG_. destr_conj RNG_.
  pose proof (proj1 PROG_) as PG1. pose proof (proj1 (proj2 PROG_)) as PG2. clear PROG_. unfold Wm in PG1, PG2. icx_cbn.
  unfold s_regs_arm, s_fix, s_vars in RE. icx_cbn. destr_conj RE.
  pose proof (hold_u64 hold bits ltac:(lia) ltac:(lia)) as Hh64.
  pose proof CST as CST'. unfold i_cst in CST'. icx_cbn. dand CST' as (_ & _ & _ & H16 & _).
  clear ROM Wob Ww FRM CST HK Hmode SREST SRET SOUT Hlens Hcodes.
  zkeysb. unfold L_HEAD, L_HEAD_LOOP, L_HEAD_BODY, L_LEAVE_LD in *.
  pose proof two64_eq as TW64.
  fp_frame_from HP0.
  tstep1 Rfd.
  zbr Rfd false.
  zstep Rfd.
  destruct (Z_lt_dec 15 bits) as [Hb16 | Hb16].
  - zbr Rfd true.
    zstep Rfd.
    lazymatch goal with |- realizes _ (zcfg _ _ (zupd ?R' ?l') ?Mx _) _ =>
      eapply (head_main (ICX u p q n ob osz w cin0 cout0 W0 K0 zc) fin MD T M0 R' l' Mx
                (IST HEAD last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                lf cf cin hold bits CX0 Hh Hfin eq_refl SI0) end;
      [ (icx_cbn; zreg) .. | icx_cbn; lia | lia | lia | lia | icx_cbn; lia | exact KM0 | exact KA0 ].
  - zbr Rfd false.
    zstep Rfd.
    assert (Hkk : exists k : nat, 16 - 8 * Z.of_nat k <= bits < 24 - 8 * Z.of_nat k /\ (1 <= k <= 2)%nat).
    { exists (Z.to_nat (2 - bits / 8)).
      rewrite Z2Nat.id by (Z.to_euclidean_division_equations; lia).
      split; [Z.to_euclidean_division_equations; lia|]. Z.to_euclidean_division_equations; lia. }
    dand Hkk as (k & Hk1 & Hk2).
    lazymatch goal with |- realizes _ (zcfg _ _ (zupd ?R' ?l') ?Mx _) _ =>
      eapply (head_loop k (ICX u p q n ob osz w cin0 cout0 W0 K0 zc) fin MD T R' l' Mx cin hold bits Hh Hfin CXl Hk1 Hk2) end;
      [ lia | icx_cbn; lia | lia | lia | (icx_cbn; zreg) .. | exact Hin | | ].
    +
      intros R' hold' j'. icx_cbn. intros. zimps. zkeys. unfold L_LEAVE_LD in *.
      pose proof (sinv_hd _ _ lf cf HEAD flags n hold' j' SI0 eq_refl ltac:((first [solve [zkeep_section; tauto] | tauto])) ltac:(left; reflexivity) ltac:(intros _; left; reflexivity)
                    ltac:(cbn; lia) ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(cbn; lia)) as SI1.
      clear H16. open_kmem KM0. destruct SAT as [Hmode SREST].
      lazymatch goal with |- realizes _ (zcfg _ _ ?Rx ?Mx _) _ =>
        eapply (KLL Rx Mx _ lf cf SI1) end.
      * unfold s_regs_leave_ld, hd_st; icx_cbn; zkeys; split_conj; try zreg; zkept.
      * exact STD.
      * unfold hd_st; split; [exact Hmode | exact SREST].
      * exact SRET.
      * exact SOUT.
      * exact Hlens.
      * exact Hcodes.
      * exact HAG.
    +
      intros R' hold' j'. icx_cbn. intros. zimps. zkeys. unfold L_HEAD_BODY in *.
      eapply (head_main (ICX u p q n ob osz w cin0 cout0 W0 K0 zc) fin MD T M0 R' [] M
                (IST HEAD last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                lf cf (cin + Z.of_nat k) hold' j' CX0 Hh Hfin eq_refl SI0);
        [ (icx_cbn; first [zreg | zkeys; cbv [zget_l alookup]; first [zkept | lia]]) .. | icx_cbn; lia | lia | lia | lia | icx_cbn; lia | exact KM0 | exact KA0 ].
Qed.

Theorem arm_HEAD_s : arm_stmt L_HEAD HEAD.
Proof. intros cx fin MD T M0 Rb l M st lf cf CX Hh Hfin Hm SI RE KM K. eapply head_body; eassumption. Qed.

End WITH_ADLER_NULL.
End FXG.
End S_Head.
