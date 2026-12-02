(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]














 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import F_memset F_memcpy Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_printf_core F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_snfile F_sn_write F_fwritex_sn F_vfprintf_sn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg Stdio_kit2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(* build-time tuning: cheaper store / call bookkeeping (Lib/StoreFast), local to this file *)
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= lia3.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
Ltac hideH H := lazymatch type of H with ?T => change T with (hide T) in H end.
Ltac show_pc := lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "PC:" pc | |- ?g => idtac "GOAL-HEAD (not evt/MS)" end.

(** replace the value of a [C4 v] cell by one with the same low 4 bytes *)
Lemma rw_cells_C4_eqv : forall m A pre v v' post, rw_cells psegs m A (pre ++ C4 v :: post) -> le4 v = le4 v' -> rw_cells psegs m A (pre ++ C4 v' :: post).
Proof.
  intros m A pre v v' post H E. eapply rw_cells_recast3; [exact H| |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]]. apply cells_wf_app. split; [exact W1|]. split; [exact I| exact W2].
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite E. reflexivity.
Qed.
Ltac c4_eqv H k v' :=
  lazymatch type of H with rw_cells _ ?m ?A ?cs =>
    let pre := eval cbv beta iota delta [firstn] in (firstn k cs) in
    let post := eval cbv beta iota delta [skipn] in (skipn (S k) cs) in
    lazymatch eval cbv beta iota delta [nth_error] in (nth_error cs k) with Some (C4 ?v) =>
      let H' := fresh in
      pose proof (rw_cells_C4_eqv m A pre v v' post) as H'; cbn [app] in H';
      specialize (H' H ltac:(unfold le4; cbn [Z_to_le_bytes]; repeat (apply (f_equal2 cons); [apply bv_eq; vm_compute; reflexivity|]); reflexivity)); clear H; rename H' into H
    end end.

(* ================================================================= *)
(** ** the %s arguments: placed against vsnprintf's ENTRY sp, then re-laid for vfprintf *)
(* ================================================================= *)
(** [args_ok3 0 0 0 D n m lo q 0]: every %s string lies below the free stack [lo, q) or above q,
    and outside the destination [D, D+n); the integer arguments are unconstrained beyond their
    ranges.  Such arguments fit any FILE / buffer span / va_list cell placed inside [lo, q). *)
Lemma arg_ok3_relayout : forall Fp' B' BS' D DS m lo sp ap' sp' w a,
  arg_ok3 0 0 0 D DS m lo sp 0 w a -> lo <= Fp' -> Fp' + 232 <= sp -> lo <= B' -> B' + BS' <= sp -> lo <= ap' -> ap' + 8 <= sp -> sp' <= sp ->
  arg_ok3 Fp' B' BS' D DS m lo sp' ap' w a.
Proof.
  intros Fp' B' BS' D DS m lo sp ap' sp' w a H H1 H2 H3 H4 H5 H6 H7. destruct a as [s|i|u|d|i|u]; cbn in H |- *; try exact H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D2 & D3 & D4 & D5 & D6). exists slack.
  repeat (split; [first [assumption | lia]|]). exact D6.
Qed.
Lemma args_ok3_relayout : forall Fp' B' BS' D DS m lo sp ap' sp' ws args,
  args_ok3 0 0 0 D DS m lo sp 0 ws args -> lo <= Fp' -> Fp' + 232 <= sp -> lo <= B' -> B' + BS' <= sp -> lo <= ap' -> ap' + 8 <= sp -> sp' <= sp ->
  args_ok3 Fp' B' BS' D DS m lo sp' ap' ws args.
Proof.
  intros Fp' B' BS' D DS m lo sp ap' sp' ws args. revert ws. induction args as [|a args IH]; intros ws H H1 H2 H3 H4 H5 H6 H7; [destruct ws; exact I|].
  cbn [args_ok3] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [Ha Hr].
  split; [eapply arg_ok3_relayout; eassumption | apply IH; assumption].
Qed.
(** .. and survive vsnprintf's own writes (its frame below q, the destination's first byte) *)
Lemma arg_ok3_frame : forall D DS m m' lo sp w a,
  arg_ok3 0 0 0 D DS m lo sp 0 w a -> munch [(lo, sp); (D, D + DS)] m m' -> arg_ok3 0 0 0 D DS m' lo sp 0 w a.
Proof.
  intros D DS m m' lo sp w a H MU. destruct a as [s|i|u|d|i|u]; cbn in H |- *; try exact H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D2 & D3 & D4 & D5 & D6). exists slack.
  split; [|repeat (split; [first [assumption | lia]|]); exact D6].
  eapply bytes_at_transport; [exact BY | exact MU |].
  cbn [disjoint_from]. rewrite length_app, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_printf_core_common.zb_length. cbn [length]. unfold zlength in *. lia.
Qed.
Lemma args_ok3_frame : forall D DS m m' lo sp ws args,
  args_ok3 0 0 0 D DS m lo sp 0 ws args -> munch [(lo, sp); (D, D + DS)] m m' -> args_ok3 0 0 0 D DS m' lo sp 0 ws args.
Proof.
  intros D DS m m' lo sp ws args. revert ws. induction args as [|a args IH]; intros ws H MU; [destruct ws; exact I|].
  cbn [args_ok3] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2].
  split; [eapply arg_ok3_frame; eassumption | apply IH; assumption].
Qed.

(* ================================================================= *)
(** ** vsnprintf *)
(* ================================================================= *)
Definition VSN_FRAME : Z := 304.
Definition VSN_DEPTH : Z := 5856.        (* 304 + DP/Pf/F_printf_iface.VF_DEPTH (vfprintf 368 + printf_core PC_DEPTH) *)

Definition vsnprintf_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (D n : Z) (r : Z) (o : list Z) (lo : Z) (canary : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (junk' : list byte) (m' : mem),
    let k := Z.min (zlength o) (n - 1) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp); (D, D + n)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ frm0 fc'
    /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ ssp_cells m' canary
    /\ rw_cells psegs m' D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n - 1 - k)) junk'].

(** vsnprintf(s, n, fmt, ap), 1 <= n: a0 = s = D (n bytes, above sp), a1 = n, a2 = fmt (static,
    NUL inside, every conversion modelled: [printf_pieces] succeeds, no floating one), a3 = ap = VA
    (the [va_area] cells above sp, outside the destination; the arguments [args_ok3] against sp). *)
Definition vsnprintf_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    let q := bv_unsigned sp in
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells psegs m D [CB (Z.to_nat n) junk] ->
    bytes_at psegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    va_area m VA slots -> args_ok3 0 0 0 D n m lo q 0 slots args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk psegs m lo q -> (lo <= q - VSN_DEPTH) -> (GLOBALS_TOP <= lo) ->
    ssp_cells m canary -> mem_inv psegs m -> frm0 fc ->
    (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
    (1 <= n) -> (q <= D) -> (D + n <= 2^47) ->
    (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
    (D + n <= VA \/ VA + 8 * zlength slots <= D) ->
    evt psegs (vsnprintf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 VSNPRINTF) fc None m (seg_rom psegs)).

Theorem vsnprintf_proof : vsnprintf_stmt.
Proof.
  unfold vsnprintf_stmt. intros until canary. cbv zeta.
  intros -> -> -> -> DST BY HF P1 VAA AOK PP FPC ST LO GLO SSP MI FRM HA0 HA Hn HD HDhi HVA VAHI SEPD.
  unfold VSN_DEPTH, GLOBALS_TOP, STATIC_SPLIT, VSNPRINTF in *.
  pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
  pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
  pose proof (rw_CB_length _ _ _ _ DST) as LJ.
  pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_printf_core_common.zb_length fmt) as LZB. rewrite LZB in AB.
  pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
  destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegs] in SSP1, SSP2. fold psegs in SSP1, SSP2.
  pose proof (munch_refl [(lo, bv_unsigned sp); (D, D + n)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 304%nat ST.
  do 5 zs. do 4 zs.
  zs. zs. zs. zs. zs.
  if_cases K1; zify_cond K1. { exfalso. rewrite ?unsigned_lit in K1 by lia. clear -K1 Hn. lia. }
  zs. zs. zs. zs. zs.
  (* c.n = n ? n-1 : 0, branch-free *)
  replace (n <? n + -1) with false by (symmetry; apply Z.ltb_ge; lia).
  change (Z.land (Z.b2z false + -1) 18446744073709551615)%Z with 18446744073709551615%Z.
  replace (Z.land 18446744073709551615 (n + -1))%Z with (n + -1)%Z
    by (rewrite Z.land_comm; change 18446744073709551615%Z with (Z.ones 64); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
  zs. zs. zs. zs. zs.
  match goal with H : rw_cells _ _ (bv_unsigned sp + -304)%Z (CB 232 ?j :: _) |- _ => rename H into FRv; set (j0 := j) in FRv; clearbody j0 end.
  lazymatch type of FRv with rw_cells _ _ _ [_; _; _; CB 8 ?j; _; _; _; _; _; _] => set (j8 := j) in FRv; clearbody j8 end.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in FRv. destruct FRv as [FZ FRv]. cbn [cells_size csize Nat.add app] in FRv.
  replace (bv_unsigned sp + -304 + Z.of_nat 232)%Z with (bv_unsigned sp + -72)%Z in FRv by lia.
  (* memset(&f, 0, sizeof f) *)
  zs. eapply evt_cut.
  { eapply memset_spec; rewrite ?unsigned_lit by lia; [ | eassumption ]. cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add]. exact FZ. }
  cbv beta. intros ms' P. unfold memset_post in P. rewrite !unsigned_lit in P by lia.
  destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m2 & -> & MUc & WMc & MI2 & FZ').
  clear FZ.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m2 MUc WMc; clear MUc WMc; try clear MI end.
  fix_ret.
  (* the zeroed FILE as cells with the field boundaries of [snfile_cells] *)
  pose proof (rw_cells_recast3 _ _ _
    [C4 z64; C4 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64;
     C8 z64; C8 z64; C4 z64; C4 z64; C8 z64; C4 z64; C4 z64; C4 z64; C4 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]
    FZ' ltac:(cbn [cells_wf cell_wf app]; repeat split) ltac:(vm_compute; reflexivity)) as FC. clear FZ'.
  (* f.write = sn_write; f.buf = buf; f.lock = -1; f.lbf = EOF; f.cookie = &c *)
  do 10 zs.
  c4_eqv FC 20%nat (Z_to_bv 64 4294967295). c4_eqv FC 21%nat (Z_to_bv 64 4294967295).
  replace (bv_unsigned sp + -72)%Z with (bv_unsigned sp + -304 + 232)%Z in FC by lia.
  (* *c.s = 0: the first byte of the destination *)
  pose proof (u8arr_of_rw_cells _ _ _ _ _ DST) as DA. clear DST.
  pose proof (u8arr_store_ok psegs _ _ _ 0%Z (Z_to_bv 64 D) DA ltac:(rewrite LJ; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
  zs. rewrite ?le1_zero. replace (Z_to_bv 64 D) with (wa (D + 0)) by (unfold wa; f_equal; lia).
  pose proof (u8arr_write psegs _ _ _ 0%Z (Z_to_bv 8 0) DA ltac:(rewrite LJ; lia)) as DA2. clear DA. store_done.
  pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as DST. rewrite upd_length, LJ in DST. clear DA2.
  assert (DST1 : forall mm, rw_cells psegs mm D [CB (Z.to_nat n) (upd junk (Z.to_nat 0) (Z_to_bv 8 0))] ->
                            rw_cells psegs mm D [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n + -1)) (skipn 1 junk)]).
  { intros mm HH. eapply rw_cells_recast3; [exact HH | cbn [cells_wf cell_wf length]; rewrite length_skipn, LJ; repeat split; lia |].
    cbn [cells_bytes cbytes app]. rewrite upd_firstn_skipn by (rewrite LJ; lia). change (firstn (Z.to_nat 0) junk) with (@nil byte). change (S (Z.to_nat 0)) with 1%nat. cbn [Datatypes.app]. rewrite app_nil_r. reflexivity. }
  apply DST1 in DST. clear DST1.
  zs. zs. zs.
  (* vfprintf(&f, fmt, ap) *)
  apply (proj1 (rw_cells_app psegs _ _ [_;_] _)) in FRv. destruct FRv as [CKC FRv]. cbn [cells_size csize Nat.add app] in FRv.
  replace (bv_unsigned sp + -72 + Z.of_nat 16)%Z with (bv_unsigned sp + -56)%Z in FRv by lia.
  pose proof vfprintf_sn_proof as VF. unfold vfprintf_sn_stmt in VF.
  zs. eapply evt_cut.
  { eapply VF with (Fp := bv_unsigned sp + -304) (D := D) (n0 := n + -1) (bufp := bv_unsigned sp + -49) (A := A) (VA := VA)
                   (junkD := skipn 1 junk) (fmt := fmt) (slots := slots) (args := args) (ps := ps) (r := r) (lo := lo) (canary := canary);
      clear VF; rewrite ?unsigned_lit by lia; unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, SNB_OFF, SNSPAN, zlength.
    all: try reflexivity.
    all: try lia.
    all: first [ unfold snfile_cells; exact FC
               | eapply rwc_eq; [exact CKC | lia]
               | exact DST | exact BY | exact HF | exact P1 | exact VAA | exact PP | exact FPC
               | replace (n + -1 + 1)%Z with n by lia; eapply args_ok3_relayout; [eapply args_ok3_frame; [exact AOK | exact MU] | lia | lia | lia | lia | lia | lia | lia]
               | match goal with |- stk _ _ _ _ => assumption end
               | split; [exact SSP1 | exact SSP2] | exact FRM | assumption
               | match goal with |- ?g => idtac "VF-OPEN:" g end ]. }
  cbv beta. intros ms' P. clear VF.
  unfold vfprintf_sn_post in P. cbv zeta in P. rewrite !unsigned_lit in P by lia.
  destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & modew & junkD' & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SSP3 & FC3 & CK3 & DST3).
  clear FC CKC DST AOK VAA BY.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call psegs mm m3 MUc WMc; clear MUc WMc; try clear MI2 end.
  fix_ret.
  clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2. cbv delta [psegs] in SSP1, SSP2. fold psegs in SSP1, SSP2.
  (* epilogue: canary check, restore *)
  zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
  do 7 zs.
  (* the frame back in one piece, released *)
  unfold snfile_cells in FC3.
  lazymatch goal with FJ : rw_cells _ ?mm (bv_unsigned sp + -304)%Z ?fcells, CK : rw_cells _ ?mm (bv_unsigned sp + -304 + 232)%Z ?ckcells,
                      FR : rw_cells _ ?mm (bv_unsigned sp + -56)%Z ?rest |- _ =>
    assert (FALL : rw_cells psegs mm (bv_unsigned sp + -304) (fcells ++ ckcells ++ rest));
    [ apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [exact FJ|];
      apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact CK | lia] |];
      cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
    | clear FJ CK FR ] end.
  cbn [app] in FALL.
  release_frame FALL ST3 (bv_unsigned sp).
  apply evt_done. unfold vsnprintf_post. cbv zeta. repeat (lazymatch goal with |- ex _ => eexists end).
  split; [cbv delta [mkR]; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI3|]. split; [exact FRM'|]. split; [exact FOK|].
  split; [exact ST3|].
  split; [split; [exact SSP1 | exact SSP2]|].
  replace (n - 1)%Z with (n + -1)%Z by lia. exact DST3.
Qed.
