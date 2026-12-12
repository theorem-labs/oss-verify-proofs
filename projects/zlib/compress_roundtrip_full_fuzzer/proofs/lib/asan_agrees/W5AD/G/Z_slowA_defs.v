(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Z_slowA_defs.v md5                                 ; global table               (0 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_slowA_defs.v md5                                  *)
(* w5a-carry (            ): A/Z_slowA_defs.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 7d95f5b9f7966e2213fce193e06c2994 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition SL_HEAD : Z := 0x93024.
Definition SL_AVJ : Z := 0x93018.
Definition SL_FILL_RA : Z := 0x930a8.
Definition SL_HASHQ : Z := 0x93130.
Definition SL_NOHASH : Z := 0x9337c.
Definition SL_LM_RA : Z := 0x9330c.
Definition SL_DECIDE : Z := 0x9340c.
Definition SL_LITQ : Z := 0x9343c.
Definition SL_AVAIL : Z := 0x935d8.
Definition SL_DIST : Z := 0x9361c.
Definition SL_INS : Z := 0x93814.
Definition SL_INSX : Z := 0x939f4.
Definition SL_FBA_RA : Z := 0x93cd0.
Definition SL_MCA_RA : Z := 0x93db4.
Definition SL_FBB_RA : Z := 0x93aa0.
Definition SL_MCB_RA : Z := 0x93b9c.
Definition SL_LTAIL : Z := 0x93c44.
Definition SL_RET0 : Z := 0x9428c.
Definition SL_TAIL : Z := 0x94294.
Definition SL_FBC_RA1 : Z := 0x9446c.
Definition SL_FBC_RA2 : Z := 0x944f8.
Definition SL_MCC_RA : Z := 0x945c0.
Definition SL_EPI : Z := 0x94850.

Definition slowA_slots (L : dlay) (flush : Z) (j16 j24 j32 j248 : word) : list cell :=
  let s := dl_As L in
  [C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz (s + 200)); C8 j16; C8 j24; C8 j32; C8 (wz 4294967295); C8 (wz (s + 80)); C8 (wz (s + 2504));
   (* 1.4 (       ,                over                  ): the 1.3.1 slot 144(sp) (s + 172) moves to 88(sp), and the
      1.3.1 slots 88..136(sp) each move up by 8; every other slot keeps its offset *)
   C8 (wz (s + 152)); C8 (wz (s + 184)); C8 (wz (s + 192)); C8 (wz (s + 172)); C8 (wz 65535); C8 (wz flush); C8 (wz (s + 5904)); C8 (wz (s + 212));
   C8 (wz (s + 5888)); C8 (wz (s + 5900)); C8 (wz (s + 96)); C8 (wz (s + 180)); C8 (wz (s + 168)); C8 (wz (s + 164)); C8 (wz (s + 176)); C8 (wz (s + 160));
   C8 (wz s); C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (s + 112)); C8 (wz (s + 120)); C8 (wz (s + 88)); C8 (wz (s + 140)); C8 (wz (s + 144)); C8 j248;
   C8 (wz (s + 128))].

Definition slowA_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition slowRA (L : dlay) (sp : Z) (gp tp : word) (x6 x7 x10 x11 x12 x13 x14 x15 x19 x20 x21 x22 x24 x25 x27 x28 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR (wz (s + 5888)) (wz (sp + -368)) gp tp (wz (s + 164)) x6 x7 (wz (s + 168)) (wz (s + 172)) x10 x11 x12 x13 x14 x15 (wz (s + 176)) (wz (s + 160)) (wz (s + 180))
      x19 x20 x21 x22 (wz SHB) x24 x25 (wz (s + 184)) x27 x28 (wz s) (wz (s + 96)) (wz (s + 5900)).

Lemma slowA_wclient : forall {wsG hsG lbG : Z} (RT : rt_sig) (Σ : rts RT) L rest0 lo sp,
  (forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ)) ->
  (shome (rt_live RT Σ) (rt_frames RT Σ) (dchunksAG L wsG hsG lbG) (dl_S L)) ->
  (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  sp <= USTACK_TOP ->
  wclient (slow_W L wsG hsG lbG rest0 lo sp) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof.
  intros wsG hsG lbG RT Σ L rest0 lo sp LV HOME INO TOP lo' hi' x Hin Hx. unfold slow_W in Hin.
  destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; inversion E; subst lo' hi'.
  - left. lia.
  - home_ac.
  - right; right; left. exists (dl_As L), 5968. split; [apply LV; do 4 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Aw L), (2 * wsG). split; [apply LV; do 3 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ap L), (2 * wsG). split; [apply LV; do 2 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ah L), (2 * hsG). split; [apply LV; right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ab L), (4 * lbG). split; [apply LV; left; reflexivity| lia].
  - destruct INO as [E0|(p & kk & INp & P1 & P2)]; [rewrite E0 in Hx; cbn in Hx; lia|].
    right; right; left. exists p, kk. split; [exact INp| lia].
Qed.
