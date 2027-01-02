(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (fdfs_only and PMfd carry the channel reader m_channel_reader; the stack bounds in rng_class and fprintf_stderr_icontract move from USTACK_TOP - 16 to USTACK_TOP - 9 and USTACK_TOP - 8; adds STACK_WOK, the 6144000 bytes of zero-mapped stack below sp0 that the launch guarantees, and win_le_wok). *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/A/RT_iface.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 204 of its 233 lines of code are new or changed and 526 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Zlib_iface.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_unwind_chain RT_iface D_defs D_kit D_libiface L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RetF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation za := the_zapi.
Local Notation wz := (Z_to_bv 64).

Definition e_test_deflate : Z := 0x861c0.
Definition e_test_inflate : Z := 0x84f40.
Definition e_compressBound : Z := 0x85674.
Definition e_deflateInit_ : Z := 0x85694.
Definition e_deflate : Z := 0x8e5b8.
Definition e_deflateEnd : Z := 0x8c630.
Definition e_inflateInit_ : Z := 0x9c594.
Definition e_inflate : Z := 0xa6b90.
Definition e_inflateEnd : Z := 0xacb98.
Definition A_ZVERSION : Z := 0x23a80.

Definition ZS_SIZEOF : Z := 112.
Definition ZS_PUB : Z := 48.

Definition ZA_IINIT_RA : Z := 0x9c6d0.
Definition ZA_UPDW_RA : Z := 0xac7d0.

Definition ZA_DINIT_COST : Z := mcost (z_dstate za) + mcost (z_dwin za) + mcost (z_dprev za) + mcost (z_dhead za) + mcost (z_dpend za) + 16.
Definition ZA_DEFLATE_COST : Z := 64.
Definition ZA_IINIT_COST : Z := mcost (z_isize za) + 16.
Definition ZA_INFLATE_COST : Z := 64.
Definition ZA_END_COST : Z := 16.
Definition ZA_STACK : Z := 0x20000.
Definition ZA_FRAMES : nat := 8.

Definition wint (rc : Z) : word := wz (rc mod 2^64).

Definition to_bytes (l : list Z) : list byte := map (Z_to_bv 8) l.

Definition zs_pub (next_in avail_in total_in next_out avail_out total_out : Z) (pad1 pad2 : list byte) : list cell :=
  [C8 (wz next_in); C4 (wz avail_in); CB 4 pad1; C8 (wz total_in); C8 (wz next_out); C4 (wz avail_out); CB 4 pad2; C8 (wz total_out)].

Definition d_chunks (As Aw Ap Ah Ab : Z) : list (Z * Z) :=
  [(Ab, z_dpend za); (Ah, z_dhead za); (Ap, z_dprev za); (Aw, z_dwin za); (As, z_dstate za)].

Definition i_chunks (w : option Z) (As : Z) : list (Z * Z) :=
  match w with Some Aw => [(Aw, z_wsize za)] | None => [] end ++ [(As, z_isize za)].

Definition in_chunk (live : list (Z * Z)) (a n : Z) : Prop := exists p k, In (p, k) live /\ p <= a /\ a + n <= p + k.

Definition za_chain (m : mem) (sp s0 : word) (ras : list Z) : Prop :=
  ras <> [] /\ uw_chain USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras.

Record zrepsA : Type := mkZrepsA {
  zr_dA : mem -> Z -> list (Z * Z) -> DS za -> Prop;
  zr_iA : mem -> Z -> list (Z * Z) -> IS za -> Prop;
  zr_dA_frame : forall m m' S ch ds, zr_dA m S ch ds ->
    agree_on (fun x => S + ZS_PUB <= x < S + ZS_SIZEOF \/ in_live ch x) m m' -> zr_dA m' S ch ds;
  zr_iA_frame : forall m m' S ch is, zr_iA m S ch is ->
    agree_on (fun x => S + ZS_PUB <= x < S + ZS_SIZEOF \/ in_live ch x) m m' -> zr_iA m' S ch is;
  zr_dA_stream : forall m S ch ds, zr_dA m S ch ds -> exists j : list byte, rw_cells asegs m (S + ZS_PUB) [CB 64 j];
  zr_iA_stream : forall m S ch is, zr_iA m S ch is -> exists j : list byte, rw_cells asegs m (S + ZS_PUB) [CB 64 j]
}.

Section Api.
Variable RT : rt_sig.
Variable R : zrepsA.

Definition strm_ok (Σ : rts RT) (m : mem) (S : Z) : Prop :=
  S mod 8 = 0 /\ (exists f k, In (f, k) (rt_frames RT Σ) /\ f <= S /\ S + ZS_SIZEOF <= f + fs_size k - 8)
  /\ acc asegs m S ZS_SIZEOF.

Definition za_env (Σ : rts RT) (m : mem) (sp : word) (lo : Z) : Prop :=
  ART RT Σ m /\ mem_inv asegs m /\ stk asegs m lo (bv_unsigned sp)
  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + ZA_STACK <= bv_unsigned sp
  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0 /\ bv_unsigned sp <= rt_sp0 RT Σ
  /\ (length (rt_frames RT Σ) + ZA_FRAMES <= FRAMES_MAX)%nat.

Definition za_same (Σ Σ' : rts RT) (cost : Z) : Prop :=
  rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
  /\ rt_credit RT Σ - cost <= rt_credit RT Σ'.

Definition in_stk (Σ : rts RT) (sp a n : Z) : Prop :=
  sp <= a /\ a + n <= USTACK_TOP - 10 /\
  forall (Σ' : rts RT) (m : mem), ART RT Σ' m -> rt_vsh RT Σ' = rt_vsh RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
    acc asegs m a n.

Lemma in_stk_lower : forall Σ sp sp' a n, sp' <= sp -> in_stk Σ sp a n -> in_stk Σ sp' a n.
Proof. intros Σ sp sp' a n Hs (H1 & H2 & H3). split; [lia|]. split; [exact H2| exact H3]. Qed.

Lemma in_stk_same : forall Σ Σ' k sp a n, za_same Σ Σ' k -> in_stk Σ sp a n -> in_stk Σ' sp a n.
Proof.
  intros Σ Σ' k sp a n (_ & _ & ES & EV & _) (H1 & H2 & H3). split; [exact H1|]. split; [exact H2|].
  intros Σ'' m HA EV' ES'. apply (H3 Σ'' m HA); [rewrite EV'; exact EV| rewrite ES'; exact ES].
Qed.

(** The input premise across a call: the runtime state moves along [za_same], the callee's stack pointer is lower. *)
Lemma ino_same : forall Σ Σ' k sp sp' a n (inp : list Z), za_same Σ Σ' k -> sp' <= sp ->
  inp = [] \/ in_chunk (rt_live RT Σ) a n \/ in_stk Σ sp a n ->
  inp = [] \/ in_chunk (rt_live RT Σ') a n \/ in_stk Σ' sp' a n.
Proof.
  intros Σ Σ' k sp sp' a n inp S Hs [E|[C|K]]; [left; exact E| right; left| right; right].
  - destruct S as (EL & _). rewrite EL. exact C.
  - exact (in_stk_lower Σ' sp sp' a n Hs (in_stk_same Σ Σ' k sp a n S K)).
Qed.


Definition compressBound_stmtA : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (n : Z),
  0 <= n < 2^30 -> a0 = wz n -> mem_inv asegs m ->
  evt asegs (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
               ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (ret_pc ra) fc None m (seg_rom asegs)
               /\ (1 <= n <= ZH_MAX -> a0' = wz (z_bound za n)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz e_compressBound) fc None m (seg_rom asegs)).

Definition deflateInit_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wint (-1) -> a2 = wz A_ZVERSION -> a3 = wz ZS_SIZEOF -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_ok Σ m S -> za_env Σ m sp lo -> LIB_A m ->
  Z.of_nat (length (rt_live RT Σ)) + 5 <= LIVE_MAX -> ZA_DINIT_COST <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflateInit_ m)))
    (fun c => exists (Σ' : rts RT) (As Aw Ap Ah Ab : Z),
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ rw_cells asegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
         /\ zr_dA R m' S (d_chunks As Aw Ap Ah Ab) (d_init za)) c
       /\ rt_live RT Σ' = d_chunks As Aw Ap Ah Ab ++ rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ - ZA_DINIT_COST <= rt_credit RT Σ').

Definition deflate_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S D C cl : Z) (ch : list (Z * Z)) (d out : list Z) (ds : DS za) (ai ao flush : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz flush -> tp = wz TP_A -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  rw_cells asegs m S (zs_pub (D + d_total_in za ds) ai (d_total_in za ds) (C + d_total_out za ds) ao (d_total_out za ds) p1 p2) ->
  zr_dA R m S ch ds -> (forall c, In c ch -> In c (rt_live RT Σ)) ->
  strm_ok Σ m S -> za_env Σ m sp lo -> LIB_A m ->
  bytes_at asegs m D (to_bytes d) -> Forall (fun c => 0 <= c < 256) d -> 0 < D -> in_chunk (rt_live RT Σ) D (zlength d) ->
  bytes_at asegs m C (to_bytes out) -> zlength out = cl -> 0 < C -> in_chunk (rt_live RT Σ) C cl ->
  (forall c, In c ch -> fst c + snd c <= C \/ C + cl <= fst c) -> (forall c, In c ch -> fst c + snd c <= D \/ D + zlength d <= fst c) ->
  (D + zlength d <= C \/ C + cl <= D) ->
  0 <= ai <= 1 -> d_total_in za ds + ai <= zlength d -> 0 <= ao <= 1 ->
  d_total_out za ds + zlength (snd (fst (d_deflate za d ds ai ao flush))) <= cl ->
  ZA_DEFLATE_COST <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflate m)))
    (fun c => exists (Σ' : rts RT) (p1' p2' : list byte),
       let '(ds', ai', ao', bs, rc) := d_deflate za d ds ai ao flush in
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (C + d_total_out za ds, C + d_total_out za ds + zlength bs)] ++ map (fun c => (fst c, fst c + snd c)) ch) m m'
         /\ rw_cells asegs m' S (zs_pub (D + d_total_in za ds') ai' (d_total_in za ds') (C + d_total_out za ds') ao' (d_total_out za ds') p1' p2')
         /\ zr_dA R m' S ch ds'
         /\ bytes_at asegs m' C (to_bytes (zstore out (d_total_out za ds) bs))) c
       /\ za_same Σ Σ' ZA_DEFLATE_COST).

Definition deflateEnd_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S As Aw Ap Ah Ab : Z) (base : list (Z * Z)) (ds : DS za) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_dA R m S (d_chunks As Aw Ap Ah Ab) ds -> rt_live RT Σ = d_chunks As Aw Ap Ah Ab ++ base ->
  d_end za ds = Z_OK ->
  strm_ok Σ m S -> za_env Σ m sp lo -> ZA_END_COST <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflateEnd m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ (exists j : list byte, rw_cells asegs m' S [CB 112 j])) c
       /\ rt_live RT Σ' = base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - ZA_END_COST <= rt_credit RT Σ').

Definition inflateInit_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz A_ZVERSION -> a2 = wz ZS_SIZEOF -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_ok Σ m S -> za_env Σ m sp lo ->
  (exists ras, In (ZA_IINIT_RA :: ras) SITE_TRACES /\ za_chain m sp s0 ras) ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> ZA_IINIT_COST <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflateInit_ m)))
    (fun c => exists (Σ' : rts RT) (As : Z),
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ rw_cells asegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
         /\ zr_iA R m' S (i_chunks None As) (i_init za)) c
       /\ rt_live RT Σ' = i_chunks None As ++ rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ - ZA_IINIT_COST <= rt_credit RT Σ').

Definition inflate_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S C cl U size As : Z) (w : option Z) (base : list (Z * Z)) (comprc uc : list Z) (is : IS za)
         (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz Z_NO_FLUSH -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub (C + i_total_in za is) 1 (i_total_in za is) (U + i_total_out za is) 1 (i_total_out za is) p1 p2) ->
  zr_iA R m S (i_chunks w As) is -> rt_live RT Σ = i_chunks w As ++ base ->
  strm_ok Σ m S -> za_env Σ m sp lo ->
  (exists ras, In (ZA_UPDW_RA :: bv_unsigned ra :: ras) SITE_TRACES /\ za_chain m sp s0 ras) ->
  bytes_at asegs m C (to_bytes comprc) -> Forall (fun c => 0 <= c < 256) comprc -> zlength comprc = cl -> 0 < C -> in_chunk base C cl ->
  bytes_at asegs m U (to_bytes uc) -> zlength uc = size -> 0 < U -> in_chunk base U size ->
  (U + size <= C \/ C + cl <= U) ->
  0 <= i_total_in za is < cl -> 0 <= i_total_out za is < size ->
  let wants := i_wants_window za comprc is && match w with None => true | Some _ => false end in
  i_total_out za is + zlength (snd (fst (i_inflate za comprc is 1 1 true))) <= size ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> mcost (z_wsize za) + ZA_INFLATE_COST <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflate m)))
    (fun c => exists (Σ' : rts RT) (w' : option Z) (p1' p2' : list byte) (ni' : Z),
       let '(is', ai', ao', bs, rc) := i_inflate za comprc is 1 1 true in
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (U + i_total_out za is, U + i_total_out za is + zlength bs)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunks w As)) m m'

         /\ rw_cells asegs m' S (zs_pub ni' ai' (i_total_in za is') (U + i_total_out za is') ao' (i_total_out za is') p1' p2')
         /\ (rc = Z_OK -> ni' = C + i_total_in za is')
         /\ zr_iA R m' S (i_chunks w' As) is'
         /\ bytes_at asegs m' U (to_bytes (zstore uc (i_total_out za is) bs))) c
       /\ (if wants then exists Aw, w' = Some Aw else w' = w)
       /\ rt_live RT Σ' = i_chunks w' As ++ base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - (if wants then mcost (z_wsize za) else 0) - ZA_INFLATE_COST <= rt_credit RT Σ').

Definition inflateEnd_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S As : Z) (w : option Z) (base : list (Z * Z)) (is : IS za) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_iA R m S (i_chunks w As) is -> rt_live RT Σ = i_chunks w As ++ base ->
  i_end za is = Z_OK ->
  strm_ok Σ m S -> za_env Σ m sp lo -> ZA_END_COST <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflateEnd m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ (exists j : list byte, rw_cells asegs m' S [CB 112 j])) c
       /\ rt_live RT Σ' = base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - ZA_END_COST <= rt_credit RT Σ').

Definition zlib_okA : Prop :=
  compressBound_stmtA /\ deflateInit_cpsA /\ deflate_cpsA /\ deflateEnd_cpsA /\ inflateInit_cpsA /\ inflate_cpsA /\ inflateEnd_cpsA.

End Api.
