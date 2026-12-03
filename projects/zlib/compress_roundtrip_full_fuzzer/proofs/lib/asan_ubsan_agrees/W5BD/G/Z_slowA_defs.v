(* W5BD clone (                         ,                       ): W5BR/G/Z_slowA_defs.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_slowA_defs.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_slowA_defs.v from live:BOBB/Z_slowA_defs.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb c1072a77da949e157845193a00743d14 *)
(* [comment removed for export] *)
(* B 1.4 (                        DEV d1): SL_* from the deflate_slow shape map (                 , 26 MOVE) and by hand (SL_LIT: 1.4 drops the `mv s5,s10` and the reload, so the fall-through of `beqz a1` is        ; SL_FPB_RA: the pc after `jal flush_pending` at        ; SL_EPI: the epilogue        ); slowA_slots and slowRA read off the 1.4 prologue         ..         (the scratch slots are now 144 / 152 / 160 / 192 / 216; s + 144 moves from ra to slot 256, s + 96 and s into slots 120 / 176); the loop invariants checked against every write in         ..         (                     ). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition SL_HEAD : Z := 0x92b78.
Definition SL_AVJ : Z := 0x92b6c.
Definition SL_FILL_RA : Z := 0x92bd4.
Definition SL_HASHQ : Z := 0x92c34.
Definition SL_NOHASH : Z := 0x92dfc.
Definition SL_LMPRE : Z := 0x92e00.
Definition SL_LM_RA : Z := 0x92ed8.
Definition SL_DECIDE : Z := 0x92f70.
Definition SL_LITQ : Z := 0x92f98.
Definition SL_LIT : Z := 0x92fb0.
Definition SL_AVAIL : Z := 0x93210.
Definition SL_FBB : Z := 0x931ac.
Definition SL_FBB_RA : Z := 0x93830.
Definition SL_FPB_RA : Z := 0x93860.
Definition SL_LTAIL : Z := 0x93874.
Definition SL_DIST : Z := 0x93258.
Definition SL_INS : Z := 0x93504.
Definition SL_INSX : Z := 0x93760.
Definition SL_FBA : Z := 0x9379c.
Definition SL_FBA_RA : Z := 0x93908.
Definition SL_FPA_RA : Z := 0x9393c.
Definition SL_RET0 : Z := 0x93d98.
Definition SL_TAIL : Z := 0x93da0.
Definition SL_FBC : Z := 0x93fa4.
Definition SL_FBC_RA : Z := 0x9409c.
Definition SL_FPC_RA : Z := 0x940d0.
Definition SL_EPI : Z := 0x941d8.
Definition SL_TRAP : Z := 0x94214.

Definition wnot (p : Z) : word := wz (Z.lxor p 18446744073709551615).

Definition slowA_slots (L : dlay) (flush : Z) (j144 j152 j160 j192 j216 : word) : list cell :=
  let s := dl_As L in
  [C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz 4097); C8 (wz (s + 200)); C8 (wz 4294967295); C8 (wz (s + 2504)); C8 (wnot (s + 2504)); C8 (wz (s + 80)); C8 (wz (s + 152));
   C8 (wz flush); C8 (wz (s + 192)); C8 (wz (s + 5904)); C8 (wz (s + 212)); C8 (wnot (s + 212)); C8 (wz (s + 5888)); C8 (wz (s + 5900)); C8 (wz (s + 96));
   C8 (wz (s + 176)); C8 (wz (s + 168)); C8 j144; C8 j152; C8 j160; C8 (wz (s + 164)); C8 (wz s); C8 (wz (s + 160));
   C8 j192; C8 (wz (s + 180)); C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 j216; C8 (wz (s + 112)); C8 (wz (s + 88)); C8 (wz (s + 120)); C8 (wz (s + 140));
   C8 (wz (s + 144))].

Definition slowA_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition slowRA (L : dlay) (sp : Z) (gp tp : word) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x26 x27 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR (wz (s + 5888)) (wz (sp + -368)) gp tp x5 x6 x7 (wz SHB) (wz (s + 172)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (s + 184)) x19 x20 x21 x22 x23 x24 (wz (s + 128)) x26 x27
      (wz s) (wz (s + 96)) (wz (s + 5900)) (wz (s + 168)).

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
