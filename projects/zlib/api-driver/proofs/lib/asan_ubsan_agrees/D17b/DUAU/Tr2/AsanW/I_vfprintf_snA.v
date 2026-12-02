(*                           (                      the printf sub-chain              handed over       ;                  ):
   r2 BUILD of             's corrected port b94ff92a (not built in r2 before). PROOFS ONLY: the 39 declarations' statements
   are unchanged (                  vs b94ff92a: 39 / 39; added: the Lib/AddrEval import). Changes:
   - r2 port fix: before `recell CKP` the check_printf flag cell's base is restated as
     `addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)` (same value): the stepper reads the flag at a numeral
     (the 11-15 ashenv had a literal there);
   -       `do 10 zs` one sentence per step (1.90 s u).
   Result (      round vp r12 over the same proof text, load 131): file 7.5 s u, slowest sentence 1.18 s u. *)
(*                         (claim              , phase 3 VSN; RULING     names kept): r2 port of the 11-15        
   D17b/AsanW/I_vfprintf_snA.v (replay-free) to D17b/DUA/Tr2/AsanW/I_vfprintf_snA.v = relabel_a1 + repath_a1 (1 symbol + offset
   relabels) and, by meaning (                  +                    , map                                      ), the
   leftover literals by the names F_printf_iface's port gave them (           approved        the FILE window, buffer floor and printf
   prefix names; AddrAU.img_lo / AddrAU.img_hi are by meaning, reported to                  ): the printf prefix AddrAU.a_printf_core_3, image high AddrAU.img_hi (as the placed F_stdout_write states it in a statement). *)
(* reloc14 7bb0aaa08c84ab67cbcb525d30a1b182 *)
(* mmap-port ((d), printf on ASan): ASan's vfprintf interceptor on vsnprintf's FILE, from musl vsnprintf's call of
   __interceptor_trampoline_vfprintf ([a1115]): ___interceptor_vfprintf (frame 48: TryAsanInitFromRtl,
   common_flags()->check_printf = 1, printf_common over the format and the va cells, then REAL(vfprintf) = musl's
   vfprintf, AsanW/F_vfprintf_snA). printf_common's contract (AsanW/I_printf_commonG.pcg_stmt) is a section
   hypothesis here. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_tryinit I_printf_lib I_printf_commonG.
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

(** POST: as vfprintf's, at the interceptor's caller: a0 = r, the FILE restored, the cookie and destination advanced,
    s0 .. s2 and ra restored, memory changed only from [lo] to the cookie's end and in the destination *)
Definition icvf_snA_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (D n0 bufp : Z) (r : Z) (o : list Z) (lo : Z) (canary : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (modew : word) (junkD' : list byte) (m' : mem),
    let k := Z.min (zlength o) n0 in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc' None m' (seg_rom asegs)
    /\ munch [(lo, bv_unsigned sp + 248); (D, D + n0 + 1)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ frm0 fc'
    /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ ssp_cells m' canary
    /\ rw_cells asegs m' (bv_unsigned sp) (snfile_cells (Z_to_bv 64 0) 0 0 0 bufp 0 modew (bv_unsigned sp + 232))
    /\ rw_cells asegs m' (bv_unsigned sp + 232) [C8 (Z_to_bv 64 (D + k)); C8 (Z_to_bv 64 (n0 - k))]
    /\ rw_cells asegs m' D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) junkD'].

(** PRE: the FILE at the caller's sp (= Fp), as vsnprintf builds it; the format (pc_str: its bytes and NUL clean;
    below STATIC_SPLIT), the va cells (pc_args for printf_common, args_ok3 for printf_core); the stack from lo, its
    clean region covering the cookie; musl's prefix string and the destination clean; the footprint *)
Definition icvf_snA_stmt : Prop :=
  forall RNG (rstk rpfx RDst : region)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (Fp D n0 bufp A VA : Z) (junkD : list byte) (fmt : list Z) (slots : list word) (args : list parg)
         (ps : list (list Z)) (r : Z) (lo : Z) (canary : word),
    Fp = bv_unsigned sp -> a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
    rw_cells asegs m Fp (snfile_cells (Z_to_bv 64 0) 0 0 0 bufp 0 (Z_to_bv 64 0) (Fp + 232)) ->
    rw_cells asegs m (Fp + 232) [C8 (Z_to_bv 64 D); C8 (Z_to_bv 64 n0)] ->
    rw_cells asegs m D [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat n0) junkD] ->
    pc_str RNG m A fmt -> (A + zlength fmt + 1 <= STATIC_SPLIT) ->
    pass1_ok (fmt ++ [0]) = true -> printf_pieces (fmt ++ [0]) args = Some (ps, r) ->
    fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    va_area m VA slots -> pc_args RNG m slots args ->
    args_ok3 Fp (Fp - SNB_OFF) SNSPAN D (n0 + 1) RNG m lo Fp (Fp - IVF_FRAME - VF_FRAME) slots args ->
    stk asegs m lo (bv_unsigned sp) -> (lo <= Fp - IVF_FRAME - VF_DEPTH) -> (KHIGH <= lo) ->
    ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
    (0 <= n0) -> (0 < bufp < 2^64) ->
    (GLOBALS_TOP <= D) -> (D + n0 + 1 <= 2^47) -> (D + n0 + 1 <= lo \/ Fp + 248 <= D) ->
    (Fp + 248 <= VA) -> (VA + 8 * zlength slots <= 2^47) -> (D + n0 + 1 <= VA \/ VA + 8 * zlength slots <= D) ->
    ashenv m ->
    rclean m rstk -> r_lo rstk <= lo -> Fp + 248 <= r_hi rstk ->
    rclean m rpfx -> inreg rpfx AddrAU.a_printf_core_3 9 -> rclean m RDst -> inreg RDst D (n0 + 1) ->
    rng RNG lo (Fp + 248 - lo) -> rng_aimg RNG -> rng RNG VA (8 * zlength slots) -> rng RNG D (n0 + 1) ->
    rrng RNG rstk -> rrng RNG rpfx -> rrng RNG RDst ->
    evtF asegs RNG (icvf_snA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n0 bufp r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAU.f___interceptor_trampoline_vfprintf) fc None m (seg_rom asegs)).

Section ICVF.
  Hypothesis PCG : pcg_stmt.

  Theorem icvf_snA_proof : icvf_snA_stmt.
  Proof.
    unfold icvf_snA_stmt. intros until canary.
    intros EFp -> -> -> FC CKC DST PSTR HSS P1 PP FPC VAA PCA AOK ST LO KH SSP MI FRM Hn0 Hbufp HD HDhi SEPD0 HVA VAHI SEPDV
      ENV RCS RSlo RShi RCP RPF RCD RDI RGstk RGimg RGva RGD RRS RRP RRD.
    subst Fp. unfold IVF_FRAME, VF_FRAME, VF_DEPTH, SNB_OFF, SNSPAN, STATIC_SPLIT, GLOBALS_TOP in *.
    assert (GLO : AddrAU.img_hi <= lo) by (unfold KHIGH in KH; lia).
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    (* the window facts *)
    pose proof (rclean_shclean _ _ RCD) as SHDc. pose proof (shclean_app_blk _ _ _ _ _ SHDc) as ABD. clear SHDc.
    assert (AW : appW [(lo, bv_unsigned sp + 248); (D, D + n0 + 1)]%Z).
    { apply appW_cons; [right; exact KH|]. apply appW_cons; [|apply appW_nil].
      clear - ABD RDI. unfold app_blk, inreg in *. cbn [fst snd]. lia. }
    assert (AS : ashsafe [(lo, bv_unsigned sp + 248); (D, D + n0 + 1)]%Z).
    { apply ashsafe_cons_high; [lia|]. apply ashsafe_cons_high; [lia|]. apply ashsafe_nil. }
    assert (HW : Forall (fun iv => GLOBALS_TOP <= fst iv) [(lo, bv_unsigned sp + 248); (D, D + n0 + 1)]%Z).
    { unfold GLOBALS_TOP. repeat constructor; cbn [fst]; lia. }
    assert (AW1 : appW [(lo, bv_unsigned sp); (bv_unsigned sp, bv_unsigned sp + 232)]%Z).
    { apply appW_cons; [right; exact KH|]. apply appW_cons; [right; unfold KHIGH in *; lia | apply appW_nil]. }
    clear ABD.
    (* the format's region as a [region] *)
    pose proof PSTR as PSTR0. destruct PSTR0 as (FBY & FHF & FA0 & FAH & FRLO & FRHI & FSH & FRR).
    set (rfmt := mkRegion A (A + zlength fmt + 1) FRLO FRHI).
    assert (RCF : rclean m rfmt) by (split; [exact FSH | unfold rfmt; cbn; unfold zlength; lia]).
    assert (RFM : inreg rfmt A (zlength (fmt ++ [0]))) by (unfold inreg, rfmt, zlength; cbn; rewrite length_app; cbn [length]; lia).
    assert (RRF : rrng RNG rfmt) by (unfold rrng, rfmt; cbn; exact FRR).
    clearbody rfmt. clear FBY FHF FSH FRR.
    (* the runtime cells this code reads *)
    pose proof ENV as ENVc. destruct ENVc as (GOT & RIC & SHB & INI & LAYc & RMEM & RPV & WCS & RRDc & C1 & C2 & C3 & CKP & C5).
    clear RIC SHB LAYc RMEM WCS RRDc C1 C2 C3 C5.
    (*                (r2 port fix): the stepper reads check_printf at a numeral address, so the flag cell's base is
       restated in addr! form (a numeral; same value) before the split (11-15's ashenv had a literal there) *)
    change (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)
      with (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)) in CKP.
    recell CKP 0%nat 1%nat [C4 (Z_to_bv 64 0); C1 (Z_to_bv 8 1); CB 3 (repeat (Z_to_bv 8 0) 3)].
    unfold va_area in VAA. destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

    match type of SEPDV with ?T => change T with (hideO T) in SEPDV end.
    pose proof (munch_refl [(lo, bv_unsigned sp + 248); (D, D + n0 + 1)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (bv_unsigned sp, bv_unsigned sp + 232)]%Z m) as MU1.
    (* __interceptor_trampoline_vfprintf: j ___interceptor_vfprintf; the frame *)
    zs.
    carve_frame 48%nat ST.
    zs. zs. zs. zs. zs.
    zs. zs. zs. zs. zs.
    (* TryAsanInitFromRtl *)
    call_sp tryinit_spec.
    all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact KH | exact RGimg | (eapply rng_sub'; [exact RGstk | lia]) | lia
               | match goal with |- ?g => idtac "TRY-OPEN:" g; fail 1 end ].
    zs. if_lit.
    (* common_flags()->check_printf *)
    zs. zs. zs. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.I_printf_lib.unsigned_lit8 by lia. zs. zs. if_lit.
    zs. zs. zs. zs. zs.
    (* printf_common(ctx, format, aq) *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV1;
      pose proof (pc_str_munch _ _ _ _ _ _ PSTR MU WM AW HW) as PSTR1;
      pose proof (pc_args_munch _ _ _ _ _ _ PCA MU WM AW HW) as PCA1
    end.
    call_sp PCG.
    all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | reflexivity | exact PSTR1 | exact PCA1 | exact P1 | exact PP | exact FPC | exact ENV1 | exact KH | exact RGimg | exact RGva
               | eassumption | (right; lia) | (eapply rng_sub'; [exact RGstk | lia]) | (unfold PCG_STK; lia) | lia
               | match goal with |- ?g => idtac "PCG-OPEN:" g; fail 1 end ].
    clear ENV1 PSTR1 PCA1.
    (* REAL(vfprintf) *)
    zs. zs. zs. zs. zs. zs.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV2;
      pose proof (pc_str_munch _ _ _ _ _ _ PSTR MU WM AW HW) as PSTR2;
      pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS2; pose proof (rclean_transport _ _ _ _ RCF MU WM AW) as RCF2;
      pose proof (rclean_transport _ _ _ _ RCP MU WM AW) as RCP2; pose proof (rclean_transport _ _ _ _ RCD MU WM AW) as RCD2;
      assert (AOK2 : args_ok3 (bv_unsigned sp) (bv_unsigned sp - 400) 648 D (n0 + 1) RNG mm lo (bv_unsigned sp - 48)
                       (bv_unsigned sp - 48 - 368) slots args)
        by (eapply args_ok3_vfA; [exact AOK | lia | exact MU1 | exact WM | exact AW1])
    end.
    destruct PSTR2 as (FBY2 & FHF2 & _).
    pose proof vfprintf_snA_proof as VFP. unfold vfprintf_snA_stmt in VFP.
    eapply evtF_cut.
    { eapply (VFP RNG rstk rfmt rpfx RDst) with (Fp := bv_unsigned sp) (D := D) (n0 := n0) (bufp := bufp) (A := A) (VA := VA)
        (junkD := junkD) (fmt := fmt ++ [0]) (slots := slots) (args := args) (ps := ps) (r := r) (lo := lo) (canary := canary).
      all: unfold IVF_FRAME, VF_FRAME, VF_DEPTH, SNB_OFF, SNSPAN, STATIC_SPLIT, GLOBALS_TOP, zlength in *; rewrite ?unsigned_lit by lia.
      all: first [ reflexivity | (rewrite ?Z_to_bv_bv_unsigned; reflexivity) | (unfold ssp_cells; split; eassumption) | exact RCS2 | exact RCF2 | exact RCP2 | exact RCD2 | exact RFM | exact RPF | exact RDI | exact RSlo
               | exact KH | exact ENV2 | exact P1 | exact PP | exact FPC | exact RGimg | exact RGva | exact RGD
               | exact RRS | exact RRF | exact RRP | exact RRD
               | (rewrite zb_app; exact FBY2)
               | (apply Forall_app; split; [eapply Forall_impl; [|exact FHF2]; intros c Hc; cbv beta in *; lia | repeat constructor; lia])
               | (match goal with |- args_ok3 _ _ _ _ _ _ _ _ _ _ _ _ => eapply AOK2 end)
               | (cbn [Cells.cells_size cells_size csize Nat.add]; reflexivity)
               | eassumption
               | (unfold hideO in SEPD0; lia) | (unfold hideO in SEPDV; lia)
               | (eapply rng_sub'; [exact RGstk | lia]) | lia
               | (rewrite length_app; cbn [length]; lia)
               | match goal with |- ?g => idtac "VF-OPEN:" g; fail 1 end ]. }
    clear VFP ENV2 RCS2 RCF2 RCP2 RCD2 AOK2 MU1.
    cbv beta. intros ms' P. unfold vfprintf_snA_post in P. cbv zeta in P. rewrite ?unsigned_lit in P by lia.
    destruct P as (z5 & z6 & z7 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & z28 & z29 & z30 & z31 & Ft & fc' & modew & junkD' & m4 & -> &
                   MUc & WMc & MI4 & FRM' & FOK & ST4 & SSP4 & ICF4 & FC4 & CK4 & DST4).
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m4 MUc WMc; clear MUc WMc end.
    fix_ret.
    (* the epilogue *)
    do 6 zs.
    lazymatch goal with FRc : rw_cells _ _ (bv_unsigned sp + -48)%Z _, STc : stk _ _ lo (bv_unsigned sp + -48)%Z |- _ =>
      release_frame FRc STc (bv_unsigned sp) end.
    try replace (bv_unsigned sp + -48 + 48)%Z with (bv_unsigned sp) by lia. rewrite ?(Z_to_bv_bv_unsigned sp).
    apply evtF_done. unfold icvf_snA_post. repeat (lazymatch goal with |- ex _ => eexists end). cbv zeta.
    split; [cbv delta [mkR]; reflexivity|].
    repeat match goal with |- _ /\ _ => split end; try eassumption.
  Qed.
End ICVF.

End CANSEC1.
