(*                           (                      the printf sub-chain              handed over       ;                  ):
   r2 BUILD of             's corrected port          (not built in r2 before; it built as ported). PROOFS ONLY: the 51
   declarations' statements are unchanged (                  vs           51 / 51). Change:     , `do 9 zs` and `do 10 zs`
   one sentence per step (they took 1.85 / 1.39 s u).
   Result (      round vp r12 over the same proof text, load 131): file 10.6 s u, slowest sentence 1.24 s u (the Qed). *)
(*                         (claim              , phase 3 VSN; RULING     names kept): r2 port of the 11-15        
   D17b/AsanW/F_vsnprintf_snA.v (replay-free) to D17b/DUA/Tr2/AsanW/F_vsnprintf_snA.v = relabel_a1 + repath_a1 (0 symbol + offset
   relabels) and, by meaning (                  +                    , map                                       ), the
   leftover literals by the names F_printf_iface's port gave them (           approved        the FILE window, buffer floor and printf
   prefix names; AddrAU.img_lo / AddrAU.img_hi are by meaning, reported to                  ): the printf prefix AddrAU.a_printf_core_3, image high AddrAU.img_hi (as the placed F_stdout_write states it in a statement). *)
(* reloc14 aaaae8dc6d4573cdfb67d48c6b24b4ad *)
(* mmap-port ((d), printf on ASan): DU/Pf/F_vsnprintf on the s16 ASan image in the footprint form: musl's
   vsnprintf(s, n, fmt, ap) ([a1115], frame 304): the stack protector, the cookie {s, n - 1}, memset of its FILE through
   ASan's memset interceptor, the FILE's fields, *c.s = 0, then vfprintf through ASan's interceptor
   (AsanW/I_vfprintf_snA, under printf_common's contract as a section hypothesis). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Bytes PropExec Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit Stdio_kit2 Stdio_kitI F_syscalls StdioFiles MonadF RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_pop_arg F_printf_iface F_pop_argL F_printf_iface3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_sn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg F_snfileA F_fwritex_sn_gen F_sn_writeA F_fwritex_snA F_vfprintf_snA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import I_printf_lib I_printf_commonG I_vfprintf_snA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.

Lemma le1_zeroA : le1 (Z_to_bv 64 0) = [Z_to_bv 8 0].
Proof. reflexivity. Qed.

(** replace the value of a [C4 v] cell by one with the same low 4 bytes *)
Lemma rw_cells_C4_eqvA : forall m A pre v v' post, rw_cells asegs m A (pre ++ C4 v :: post) -> le4 v = le4 v' -> rw_cells asegs m A (pre ++ C4 v' :: post).
Proof.
  intros m A pre v v' post H E. eapply rw_cells_recast3; [exact H| |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]]. apply cells_wf_app. split; [exact W1|]. split; [exact I| exact W2].
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite E. reflexivity.
Qed.
End CANSEC1.
Ltac c4_eqvA H k v' :=
  lazymatch type of H with rw_cells _ ?m ?A ?cs =>
    let pre := eval cbv beta iota delta [firstn] in (firstn k cs) in
    let post := eval cbv beta iota delta [skipn] in (skipn (S k) cs) in
    lazymatch eval cbv beta iota delta [nth_error] in (nth_error cs k) with Some (C4 ?v) =>
      let H' := fresh in
      pose proof (rw_cells_C4_eqvA m A pre v v' post) as H'; cbn [app] in H';
      specialize (H' H ltac:(unfold le4; cbn [Z_to_le_bytes]; repeat (apply (f_equal2 cons); [apply bv_eq; vm_compute; reflexivity|]); reflexivity)); clear H; rename H' into H
    end end.

Section CANSEC2. Context {rc : runConstT}.

(** the %s arguments, placed against vsnprintf's entry sp (below the free stack or above it, apart from the
    destination), re-laid for any FILE / buffer span / va_list cell inside the free stack (DU's arg_ok3_relayout) *)
Lemma arg_ok3_relayoutA : forall Fp' B' BS' D DS RNG m lo sp ap' sp' w a,
  arg_ok3 0 0 0 D DS RNG m lo sp 0 w a -> lo <= Fp' -> Fp' + 232 <= sp -> lo <= B' -> B' + BS' <= sp -> lo <= ap' -> ap' + 8 <= sp -> sp' <= sp ->
  arg_ok3 Fp' B' BS' D DS RNG m lo sp' ap' w a.
Proof.
  intros Fp' B' BS' D DS RNG m lo sp ap' sp' w a H H1 H2 H3 H4 H5 H6 H7. destruct a as [s|i|u|d|i|u]; cbn in H |- *; try exact H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D2 & D3 & D4 & D5 & D6 & RG & RR). exists slack.
  repeat (split; [first [assumption | lia]|]). exact RR.
Qed.
Lemma args_ok3_relayoutA : forall Fp' B' BS' D DS RNG m lo sp ap' sp' ws args,
  args_ok3 0 0 0 D DS RNG m lo sp 0 ws args -> lo <= Fp' -> Fp' + 232 <= sp -> lo <= B' -> B' + BS' <= sp -> lo <= ap' -> ap' + 8 <= sp -> sp' <= sp ->
  args_ok3 Fp' B' BS' D DS RNG m lo sp' ap' ws args.
Proof.
  intros Fp' B' BS' D DS RNG m lo sp ap' sp' ws args. revert ws. induction args as [|a args IH]; intros ws H H1 H2 H3 H4 H5 H6 H7; [destruct ws; exact I|].
  cbn [args_ok3] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [Ha Hr].
  split; [eapply arg_ok3_relayoutA; eassumption | apply IH; assumption].
Qed.
(** .. and survive vsnprintf's own writes (its frame below sp, the destination's first byte) *)
Lemma arg_ok3_frameA : forall D DS RNG m m' lo sp w a,
  arg_ok3 0 0 0 D DS RNG m lo sp 0 w a -> munch [(lo, sp); (D, D + DS)] m m' -> wmono asegs m m' -> appW [(lo, sp); (D, D + DS)] ->
  arg_ok3 0 0 0 D DS RNG m' lo sp 0 w a.
Proof.
  intros D DS RNG m m' lo sp w a H MU WM AW. destruct a as [s|i|u|d|i|u]; cbn in H |- *; try exact H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D2 & D3 & D4 & D5 & D6 & RG & r & RC & IR & RR). exists slack.
  split; [|repeat (split; [first [assumption | lia]|])].
  - eapply bytes_at_transport; [exact BY | exact MU |].
    cbn [disjoint_from]. rewrite length_app, zb_length. cbn [length]. unfold zlength in *. lia.
  - exists r. split; [| split; [exact IR | exact RR]]. eapply rclean_transport; [exact RC | exact MU | exact WM | exact AW].
Qed.
Lemma args_ok3_frameA : forall D DS RNG m m' lo sp ws args,
  args_ok3 0 0 0 D DS RNG m lo sp 0 ws args -> munch [(lo, sp); (D, D + DS)] m m' -> wmono asegs m m' -> appW [(lo, sp); (D, D + DS)] ->
  args_ok3 0 0 0 D DS RNG m' lo sp 0 ws args.
Proof.
  intros D DS RNG m m' lo sp ws args. revert ws. induction args as [|a args IH]; intros ws H MU WM AW; [destruct ws; exact I|].
  cbn [args_ok3] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2].
  split; [eapply arg_ok3_frameA; eassumption | apply IH; assumption].
Qed.

(* ================================================================= *)
(** ** vsnprintf *)
(* ================================================================= *)
Definition VSN_FRAME : Z := 304.
(** 304 + the interceptor's 48 + vfprintf's VF_DEPTH (368 + printf_core's PC_DEPTH); covers printf_common's 2320 and
    the memset interceptor's 2240 *)
Definition VSN_DEPTH : Z := 5904.

Definition vsnA_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (D n : Z) (r : Z) (o : list Z) (lo : Z) (canary : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (junk' : list byte) (m' : mem),
    let k := Z.min (zlength o) (n - 1) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc' None m' (seg_rom asegs)
    /\ munch [(lo, bv_unsigned sp); (D, D + n)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ frm0 fc'
    /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ ssp_cells m' canary
    /\ rw_cells asegs m' D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n - 1 - k)) junk'].

(** vsnprintf(s = D, n, fmt = A, ap = VA), 1 <= n < 2^31: the destination above the image, apart from the free stack;
    the format (pc_str, below STATIC_SPLIT, modelled by PrintfL); the va cells above sp, apart from the destination,
    pc_args for printf_common and args_ok3 against the entry sp for printf_core; the stack and its clean region;
    musl's prefix string and the destination clean; the runtime cells; the footprint *)
Definition vsnA_stmt : Prop :=
  forall RNG (rstk rpfx RDst : region)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells asegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 ->
    pc_str RNG m A fmt -> (A + zlength fmt + 1 <= STATIC_SPLIT) ->
    pass1_ok (fmt ++ [0]) = true -> printf_pieces (fmt ++ [0]) args = Some (ps, r) ->
    fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    va_area m VA slots -> pc_args RNG m slots args -> args_ok3 0 0 0 D n RNG m lo (bv_unsigned sp) 0 slots args ->
    stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - VSN_DEPTH) -> (KHIGH <= lo) -> bv_unsigned sp < 2^47 ->
    ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
    (GLOBALS_TOP <= D) -> (D + n <= 2^47) -> (D + n <= lo \/ bv_unsigned sp <= D) ->
    (bv_unsigned sp <= VA) -> (VA + 8 * zlength slots <= 2^47) -> (D + n <= VA \/ VA + 8 * zlength slots <= D) ->
    ashenv m ->
    rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk ->
    rclean m rpfx -> inreg rpfx AddrAU.a_printf_core_3 9 -> rclean m RDst -> inreg RDst D n ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG VA (8 * zlength slots) -> rng RNG D n ->
    rrng RNG rstk -> rrng RNG rpfx -> rrng RNG RDst ->
    evtF asegs RNG (vsnA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 VSNPRINTF) fc None m (seg_rom asegs)).

Section VSN.
  Hypothesis PCG : pcg_stmt.

  Theorem vsnA_proof : vsnA_stmt.
  Proof.
    unfold vsnA_stmt. intros until canary.
    intros -> -> -> -> DST Hn PSTR HSS P1 PP FPC VAA PCA AOK ST LO KH SPHI SSP MI FRM HD HDhi SEPD0 HVA VAHI SEPDV
      ENV RCS RSlo RShi RCP RPF RCD RDI RGstk RGimg RGva RGD RRS RRP RRD.
    unfold VSN_DEPTH, GLOBALS_TOP, STATIC_SPLIT, VSNPRINTF in *.
    assert (GLO : AddrAU.img_hi <= lo) by (unfold KHIGH in KH; lia).
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (rw_CB_lengthA _ _ _ _ DST) as LJ.
    pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    (* the window facts *)
    pose proof (rclean_shclean _ _ RCD) as SHDc. pose proof (shclean_app_blk _ _ _ _ _ SHDc) as ABD. clear SHDc.
    assert (DAPP : D + n + 8 <= KLOW \/ KHIGH <= D) by (clear - ABD RDI; unfold app_blk, inreg in *; lia).
    assert (AW : appW [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { apply appW_cons; [right; exact KH|]. apply appW_cons; [|apply appW_nil]. cbn [fst snd]. lia. }
    assert (AS : ashsafe [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { apply ashsafe_cons_high; [lia|]. apply ashsafe_cons_high; [lia|]. apply ashsafe_nil. }
    clear ABD.
    pose proof (munch_refl [(lo, bv_unsigned sp); (D, D + n)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    carve_frame 304%nat ST.
    zs. zs. zs. zs. zs.
    zs. zs. zs. zs.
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
    apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FRv. destruct FRv as [FZ FRv]. cbn [cells_size csize Nat.add app] in FRv.
    replace (bv_unsigned sp + -304 + Z.of_nat 232)%Z with (bv_unsigned sp + -72)%Z in FRv by lia.
    (* memset(&f, 0, sizeof f) through ASan's memset *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV1;
      pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS1
    end.
    zs. eapply evtF_cut.
    { eapply (memset_callZ RNG (r_lo rstk) (r_hi rstk) (r_rlo rstk) (r_rhi rstk)); rewrite ?unsigned_lit by lia.
      all: first [ (cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add]; exact FZ) | eassumption | exact KH | exact ENV1
                 | exact (rclean_shclean _ _ RCS1) | exact RGimg | exact RRS
                 | (eapply rng_sub'; [exact RGstk | lia]) | lia
                 | match goal with |- ?g => idtac "MEMSET-OPEN:" g; fail 1 end ]. }
    clear ENV1 RCS1.
    cbv beta. intros ms' P. unfold memset_postZ in P. rewrite ?unsigned_lit in P by lia.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m2 & -> & MUc & WMc & MI2 & ST2 & FZ').
    clear FZ.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m2 MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    (* the zeroed FILE as cells with the field boundaries of [snfile_cells] *)
    pose proof (rw_cells_recast3 _ _ _
      [C4 z64; C4 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64;
       C8 z64; C8 z64; C4 z64; C4 z64; C8 z64; C4 z64; C4 z64; C4 z64; C4 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64]
      FZ' ltac:(cbn [cells_wf cell_wf app]; repeat split) ltac:(vm_compute; reflexivity)) as FC. clear FZ'.
    (* f.write = sn_write; f.buf = buf; f.lock = -1; f.lbf = EOF; f.cookie = &c *)
    zs. zs. zs. zs. zs.
    zs. zs. zs. zs. zs.
    c4_eqvA FC 20%nat (Z_to_bv 64 4294967295). c4_eqvA FC 21%nat (Z_to_bv 64 4294967295).
    replace (bv_unsigned sp + -72)%Z with (bv_unsigned sp + -304 + 232)%Z in FC by lia.
    (* *c.s = 0: the first byte of the destination *)
    pose proof (u8arr_of_rw_cells _ _ _ _ _ DST) as DA. clear DST.
    pose proof (u8arr_store_ok asegs _ _ _ 0%Z (Z_to_bv 64 D) DA ltac:(rewrite LJ; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
    zs. rewrite ?le1_zeroA. replace (Z_to_bv 64 D) with (wa (D + 0)) by (unfold wa; f_equal; lia).
    pose proof (u8arr_write asegs _ _ _ 0%Z (Z_to_bv 8 0) DA ltac:(rewrite LJ; lia)) as DA2. clear DA. store_done.
    pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as DST. rewrite upd_length, LJ in DST. clear DA2.
    assert (DST1 : forall mm, rw_cells asegs mm D [CB (Z.to_nat n) (upd junk (Z.to_nat 0) (Z_to_bv 8 0))] ->
                              rw_cells asegs mm D [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n + -1)) (skipn 1 junk)]).
    { intros mm HH. eapply rw_cells_recast3; [exact HH | cbn [cells_wf cell_wf length]; rewrite length_skipn, LJ; repeat split; lia |].
      cbn [cells_bytes cbytes app]. rewrite upd_firstn_skipn by (rewrite LJ; lia). change (firstn (Z.to_nat 0) junk) with (@nil byte). change (S (Z.to_nat 0)) with 1%nat. cbn [Datatypes.app]. rewrite app_nil_r. reflexivity. }
    apply DST1 in DST. clear DST1.
    zs. zs. zs.
    (* vfprintf(&f, fmt, ap), through ASan's interceptor *)
    apply (proj1 (rw_cells_app asegs _ _ [_;_] _)) in FRv. destruct FRv as [CKC FRv]. cbn [cells_size csize Nat.add app] in FRv.
    replace (bv_unsigned sp + -72 + Z.of_nat 16)%Z with (bv_unsigned sp + -56)%Z in FRv by lia.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV2;
      pose proof (pc_str_munch _ _ _ _ _ _ PSTR MU WM AW ltac:(repeat constructor; cbn [fst]; unfold GLOBALS_TOP; lia)) as PSTR2;
      pose proof (pc_args_munch _ _ _ _ _ _ PCA MU WM AW ltac:(repeat constructor; cbn [fst]; unfold GLOBALS_TOP; lia)) as PCA2;
      pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS2;
      pose proof (rclean_transport _ _ _ _ RCP MU WM AW) as RCP2; pose proof (rclean_transport _ _ _ _ RCD MU WM AW) as RCD2;
      pose proof (args_ok3_frameA _ _ _ _ _ _ _ _ _ AOK MU WM AW) as AOK2
    end.
    pose proof (icvf_snA_proof PCG) as ICV. unfold icvf_snA_stmt in ICV.
    zs. eapply evtF_cut.
    { eapply (ICV RNG rstk rpfx RDst) with (Fp := bv_unsigned sp + -304) (D := D) (n0 := n + -1) (bufp := bv_unsigned sp + -49) (A := A) (VA := VA)
                     (junkD := skipn 1 junk) (fmt := fmt) (slots := slots) (args := args) (ps := ps) (r := r) (lo := lo) (canary := canary).
      all: unfold IVF_FRAME, VF_FRAME, VF_DEPTH, SNB_OFF, SNSPAN, STATIC_SPLIT, GLOBALS_TOP, zlength in *; rewrite ?unsigned_lit by lia.
      all: first [ reflexivity | (rewrite ?Z_to_bv_bv_unsigned; reflexivity) | (unfold ssp_cells; split; eassumption)
                 | (unfold snfile_cells; exact FC) | (eapply rwc_eqA; [exact CKC | lia])
                 | exact DST | exact PSTR2 | exact PCA2 | exact P1 | exact PP | exact FPC | exact VAA | exact ENV2
                 | exact RCS2 | exact RCP2 | exact RCD2 | exact RPF | exact KH | exact RSlo | exact RGimg | exact RGva
                 | exact RRS | exact RRP | exact RRD
                 | (replace (n + -1 + 1) with n by lia; first [exact RDI | exact RGD])
                 | (replace (n + -1 + 1) with n by lia; eapply args_ok3_relayoutA; [exact AOK2 | lia | lia | lia | lia | lia | lia | lia])
                 | (eapply rng_sub'; [exact RGstk | lia]) | (replace (n + -1 + 1) with n by lia; exact RGD)
                 | eassumption | lia
                 | match goal with |- ?g => idtac "ICVF-OPEN:" g; fail 1 end ]. }
    clear ICV ENV2 PSTR2 PCA2 RCS2 RCP2 RCD2 AOK2.
    cbv beta. intros ms' P. unfold icvf_snA_post in P. cbv zeta in P. rewrite ?unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & modew & junkD' & m3 & -> &
                   MUc & WMc & MI3 & FRM' & FOK & ST3 & SSP3 & FC3 & CK3 & DST3).
    clear FC CKC DST AOK VAA.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m3 MUc WMc; clear MUc WMc; try clear MI2 end.
    fix_ret.
    clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    (* epilogue: canary check, restore *)
    zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
    do 7 zs.
    (* the frame back in one piece, released *)
    unfold snfile_cells in FC3.
    lazymatch goal with FJ : rw_cells _ ?mm (bv_unsigned sp + -304)%Z ?fcells, CK : rw_cells _ ?mm (bv_unsigned sp + -304 + 232)%Z ?ckcells,
                        FR : rw_cells _ ?mm (bv_unsigned sp + -56)%Z ?rest |- _ =>
      assert (FALL : rw_cells asegs mm (bv_unsigned sp + -304) (fcells ++ ckcells ++ rest));
      [ apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact FJ|];
        apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eqA; [exact CK | lia] |];
        cbn [cells_size csize Nat.add app]; eapply rwc_eqA; [exact FR | lia]
      | clear FJ CK FR ] end.
    cbn [app] in FALL.
    release_frame FALL ST3 (bv_unsigned sp).
    apply evtF_done. unfold vsnA_post. cbv zeta. repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI3|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [exact ST3|].
    split; [split; [exact SSP1 | exact SSP2]|].
    replace (n - 1)%Z with (n + -1)%Z by lia. exact DST3.
  Qed.
End VSN.

End CANSEC2.
