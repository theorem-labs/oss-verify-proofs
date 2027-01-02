(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trstA7.v md5                                  *)
(* w5a-carry (            ): A/Z_trstA7.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreesTab ubsan_halts.Z.SendModel
  ubsan_halts.Z.BitsModel ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel
  ubsan_halts.Z.CompressModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trstA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trstA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trstA3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trstA6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).

Definition ast_loop_post (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (T mc : Z) (R : deflate_state)
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x6 x7 x8 x9 x12 x16 x17 x19 x22 x24 x25 x26 x27 x28 x29 x31 wbb PB' PD' BB' BV' m',
    ms' = MS (astR L T (mc + 1) x1 x5 x6 x7 x8 x9 x12 x16 x17 x19 x22 x24 x25 x26 x27 x28 x29 x31 sp gp tp) F (wz ST_EXIT) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB' PD' wbb (wz BV') /\ bv_unsigned wbb mod 2^16 = BB' mod 2^16
    /\ R = upd4 s PB' PD' BB' BV'.

Section STL.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).

Lemma ast_iter : forall (s : deflate_state) (t : tree_id) (tfc tdl bfc bdl : arr) (T N mc n : Z) (f : nat) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV prevlen nextlen count mx mn : Z) (wbb : word)
    (x1 x7 x12 x16 x19 x22 x24 x25 x27 x28 x29 x31 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  rw_cells asegs m0 (bv_unsigned sp + 8) (ast_slots L) -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 4 * lbG <= bv_unsigned sp -> bv_unsigned sp + 160 <= 2^47 ->
  ct_readable (Wem L lbG) m0 T tfc tdl N -> tdl = tree_dl s t -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> mc + 1 < N -> N <= 573 ->
  ct_readable (Wem L lbG) m0 (dl_As L + 2748) bfc bdl 39 -> bfc = ds_bl_tree_fc s -> bdl = ds_bl_tree_dl s ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get bfc i < 65536) ->
  (forall i, 0 <= i <= mc -> 0 <= arr_get tdl i <= 15) -> (forall i, 0 <= i < N -> 0 <= arr_get tdl i < 65536) ->
  0 <= n <= mc -> nextlen = arr_get tdl n ->
  0 <= BV <= 16 -> 0 <= PD -> 0 <= count < mx -> (mx = 138 \/ mx = 6 \/ mx = 7) -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  (mn = 4 \/ prevlen = nextlen \/ nextlen = 0) ->
  R = send_tree_loop (S f) (upd4 s PB PD BB BV) t mc n prevlen nextlen count mx mn ->
  send_tree_ok (4 * lbG) (S f) (upd4 s PB PD BB BV) t mc n prevlen nextlen count mx mn ->
  evt asegs (ast_trip_post L wsG hsG lbG s t T mc (n + 1) (arr_get tdl (n + 1)) f R sp gp tp F fc m0)
      (MS (astR L T (mc + 1) x1 (wz mn) (wz prevlen) x7 (wz nextlen) (wz n) x12 x16 (wz mx) x19 x22 x24 x25 (wz count) x27 x28 x29 x31 sp gp tp) F (wz ST_LOOP) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HBB MI MU WM AM FRS SPs SPb SPH RDT Etdl RT1 RT2 RmcN RN RDB Ebfc Ebdl RBf RTl RTn Rn Enl RBV RPD Rc Rmx Rmn Rpl INV ER OK.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (HL : forall i, Len (upd4 s PB PD BB BV) t i = arr_get tdl i) by (intros i; unfold Len; rewrite upd4_tree_dl, <- Etdl; reflexivity).
  pose proof (RTl n Rn) as Rcl. rewrite <- Enl in Rcl.
  pose proof (RTn (n + 1) ltac:(lia)) as Rnl'.
  destruct (RDT m MU WM MI (n + 1) ltac:(lia)) as [_ RDl].
  assert (Rmn1 : 1 <= mn) by lia.
  unfold astR, ST_LOOP.
  zstep. zstep. shl_norm. zstep. zstep. reg_as (T + (n + 1) * 4 + 2) (T + 4 * (n + 1) + 2).
  ck3. zstep. sl.
  zs. rewrite (zx16_small (arr_get tdl (n + 1))) by lia. zs2.
  zstep. br_cases K1.
  -
    rewrite st_step_emit in ER by (try lia; left; lia). apply st_ok_emit in OK; [|lia| left; lia]. destruct OK as [OK1 OK2]. rewrite HL in ER, OK2.
    eapply (ast_emit RT AF Σ L LAY INs INb s t bfc bdl T mc (n + 1) f R m0 PB PD BB BV prevlen nextlen (arr_get tdl (n + 1)) count mx mn wbb); try eassumption; lia.
  - zstep. br_cases_s K2.
    +
      rewrite st_step_keep in ER by (try lia; rewrite HL; exact K2). apply st_ok_keep in OK; [|lia|lia| rewrite HL; exact K2]. rewrite HL in ER, OK.
      zstep.
      eapply (ast_latch L s t T mc (n + 1) (arr_get tdl (n + 1)) f R m0 PB PD BB BV prevlen (count + 1) mx mn wbb); try eassumption; lia.
    + rewrite st_step_emit in ER by (try lia; right; rewrite HL; exact K2). apply st_ok_emit in OK; [|lia| right; rewrite HL; exact K2]. destruct OK as [OK1 OK2]. rewrite HL in ER, OK2.
      eapply (ast_emit RT AF Σ L LAY INs INb s t bfc bdl T mc (n + 1) f R m0 PB PD BB BV prevlen nextlen (arr_get tdl (n + 1)) count mx mn wbb); try eassumption; lia.
Qed.

Lemma ast_loop : forall (f : nat) (s : deflate_state) (t : tree_id) (tfc tdl bfc bdl : arr) (T N mc : Z) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV n prevlen nextlen count mx mn : Z) (wbb : word)
    (x1 x7 x12 x16 x19 x22 x24 x25 x27 x28 x29 x31 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  rw_cells asegs m0 (bv_unsigned sp + 8) (ast_slots L) -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 4 * lbG <= bv_unsigned sp -> bv_unsigned sp + 160 <= 2^47 ->
  ct_readable (Wem L lbG) m0 T tfc tdl N -> tdl = tree_dl s t -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> mc + 1 < N -> N <= 573 ->
  ct_readable (Wem L lbG) m0 (dl_As L + 2748) bfc bdl 39 -> bfc = ds_bl_tree_fc s -> bdl = ds_bl_tree_dl s ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get bfc i < 65536) ->
  (forall i, 0 <= i <= mc -> 0 <= arr_get tdl i <= 15) -> (forall i, 0 <= i < N -> 0 <= arr_get tdl i < 65536) ->
  0 <= n <= mc -> nextlen = arr_get tdl n -> Z.of_nat (S f) = mc + 1 - n ->
  0 <= BV <= 16 -> 0 <= PD -> 0 <= count < mx -> (mx = 138 \/ mx = 6 \/ mx = 7) -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  (mn = 4 \/ prevlen = nextlen \/ nextlen = 0) ->
  R = send_tree_loop (S f) (upd4 s PB PD BB BV) t mc n prevlen nextlen count mx mn ->
  send_tree_ok (4 * lbG) (S f) (upd4 s PB PD BB BV) t mc n prevlen nextlen count mx mn ->
  evt asegs (ast_loop_post L wsG hsG lbG s T mc R sp gp tp F fc m0)
      (MS (astR L T (mc + 1) x1 (wz mn) (wz prevlen) x7 (wz nextlen) (wz n) x12 x16 (wz mx) x19 x22 x24 x25 (wz count) x27 x28 x29 x31 sp gp tp) F (wz ST_LOOP) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  induction f as [|f IH]; intros until m; intros EMH HBB MI MU WM AM FRS SPs SPb SPH RDT Etdl RT1 RT2 RmcN RN RDB Ebfc Ebdl RBf RTl RTn Rn Enl Ef RBV RPD Rc Rmx Rmn Rpl INV ER OK.
  - callA (ast_iter s t tfc tdl bfc bdl T N mc n 0%nat R m0 PB PD BB BV prevlen nextlen count mx mn wbb).
    1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. } 1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. }
    1:{ exact RDT. } 1:{ exact Etdl. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RmcN. } 1:{ exact RN. }
    1:{ exact RDB. } 1:{ exact Ebfc. } 1:{ exact Ebdl. } 1:{ exact RBf. } 1:{ exact RTl. } 1:{ exact RTn. }
    1:{ exact Rn. } 1:{ exact Enl. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact Rc. } 1:{ exact Rmx. } 1:{ exact Rmn. } 1:{ exact Rpl. } 1:{ exact INV. } 1:{ exact ER. } 1:{ exact OK. }
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [exfalso; lia|].
    match goal with E : R = send_tree_loop 0 _ _ _ _ _ _ _ _ _ |- _ => rewrite send_loop_0 in E; rename E into ER' end.
    apply evt_done. unfold ast_loop_post. do 24 eexists.
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption| exact ER'].
  - callA (ast_iter s t tfc tdl bfc bdl T N mc n (S f) R m0 PB PD BB BV prevlen nextlen count mx mn wbb).
    1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. } 1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. }
    1:{ exact RDT. } 1:{ exact Etdl. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RmcN. } 1:{ exact RN. }
    1:{ exact RDB. } 1:{ exact Ebfc. } 1:{ exact Ebdl. } 1:{ exact RBf. } 1:{ exact RTl. } 1:{ exact RTn. }
    1:{ exact Rn. } 1:{ exact Enl. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact Rc. } 1:{ exact Rmx. } 1:{ exact Rmn. } 1:{ exact Rpl. } 1:{ exact INV. } 1:{ exact ER. } 1:{ exact OK. }
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [|exfalso; lia].
    clear MU WM MI EMH HBB.
    match goal with E : R = send_tree_loop (S f) _ _ _ _ _ _ _ _ _, O : send_tree_ok _ (S f) _ _ _ _ _ _ _ _ _, I : (_ = 4 \/ _ = _ \/ _ = 0) |- _ =>
      eapply (IH s t tfc tdl bfc bdl T N mc R m0); [eassumption| eassumption| eassumption| eassumption| eassumption| exact AM| exact FRS| exact SPs| exact SPb| exact SPH
        | exact RDT| exact Etdl| exact RT1| exact RT2| exact RmcN| exact RN| exact RDB| exact Ebfc| exact Ebdl| exact RBf| exact RTl| exact RTn| lia| reflexivity| lia
        | assumption| assumption| assumption| assumption| assumption| assumption| exact I| exact E| exact O] end.
Qed.
End STL.
