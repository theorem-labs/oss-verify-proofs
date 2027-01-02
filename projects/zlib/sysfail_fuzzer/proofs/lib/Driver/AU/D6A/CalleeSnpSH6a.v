(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode SysStep Arr FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import StdioFiles Stdio_kit AImg MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow SysStepF ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a CalleeF6a AsanMemset6a AsanFwrite6a RoBytes6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeSnp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_printf_iface F_printf_iface3 F_tryinit I_printf_commonG F_vsnprintf_snA I_vsnprintf_snA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_snfileA F_sn_writeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require F_syscalls ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSnp6aP CalleeSnpH6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_vsnprintf_hA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require I_pcgWalkH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require I_vsnprintf_hAP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Local Ltac if_litF :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.

Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

Section CANSESH. Context {rc : runConstT}.
Notation mem := (word -> option byte).



Definition hstrA (RNG : footprint) (m : mem) (D n lo sp a : Z) (s : list Z) : Prop :=
  exists slack : list byte,
    bytes_at asegs m a (zb s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256) s
    /\ bytes_at asegs m (a + zlength s + 1) slack /\ (- (a + zlength s + 1)) mod 8 <= zlength slack
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m a (zlength s + 1)
    /\ rng RNG a (zlength s + 1 + zlength slack)
    /\ 232 <= a /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m a (zlength s + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG a (zlength s + 1)
    /\ (a + zlength s + 1 + zlength slack <= lo \/ sp <= a)
    /\ (a + zlength s + 1 + zlength slack <= D \/ D + n <= a)
    /\ a + zlength s + 1 + zlength slack <= 2 ^ 47.

 
Definition hsnp_slotA (RNG : footprint) (m : mem) (D n lo sp : Z) (w : word) (a : PL.parg) : Prop :=
  match a with
  | PL.PA_s s => astr_ok RNG m (bv_unsigned w) s \/ hstrA RNG m D n lo sp (bv_unsigned w) s
  | _ => aarg_ok RNG m w a
  end.
Fixpoint hsnp_slotsA (RNG : footprint) (m : mem) (D n lo sp : Z) (slots : list word) (args : list PL.parg) : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with
                  | [] => False
                  | w :: slots' => hsnp_slotA RNG m D n lo sp w a /\ hsnp_slotsA RNG m D n lo sp slots' args'
                  end
  end.

 
Definition snprintf_runSH6a : Prop :=
  forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A : Z) (junk : list byte) (fmt : list Z) (stw : list word) (args : list PL.parg)
         (ps : list (list Z)) (r : Z) (lo : Z) (canary : word),
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A ->
    rw_cells asegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 -> AddrAUS.img_hi <= D ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m D n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m D n ->
    astr_ok RNG m A fmt -> PL.pass1_ok (fmt ++ [0]) = true -> pfx_ok RNG m ->
    bytes_at asegs m (bv_unsigned sp) (u64s stw) -> hsnp_slotsA RNG m D n lo (bv_unsigned sp) ([a3; a4; a5; a6; a7] ++ stw) args ->
    PL.printf_pieces (fmt ++ [0]) args = Some (ps, r) -> PL.fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - SNP6A_STK -> KHIGH <= lo ->
    bv_unsigned sp + 8 * zlength stw < 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (bv_unsigned sp) SNP6A_STK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (bv_unsigned sp - SNP6A_STK) SNP6A_STK ->
    ssp_cells m canary -> mem_inv asegs m -> ashenv m -> frm0 fc ->
    (D + n <= lo \/ bv_unsigned sp + 8 * zlength stw <= D) ->
    rng RNG lo (bv_unsigned sp - lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG (bv_unsigned sp - SNP6A_STK) SNP6A_STK ->
    rng RNG lo (bv_unsigned sp + 8 * zlength stw - lo) ->
    rng_aimg RNG -> rng RNG D n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG D n ->
    evtF asegs RNG (snp6a_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A6A_SNPRINTF_TR) fc None m (seg_rom asegs)).

 
Lemma arg_ok3_of_hstr : forall RNG m D n lo sp w s,
  hstrA RNG m D n lo sp (bv_unsigned w) s -> arg_ok3 0 0 0 D n RNG m lo sp 0 w (PL.PA_s s) /\ zlength s + 1 <= 2^40.
Proof.
  intros RNG m D n lo sp w s (slack & BY & HF & SL & PAD & SHZ & RG & A232 & AW & WS & DS & DD & AH).
  set (P := bv_unsigned w) in *.
  assert (L0 : 0 <= zlength s) by (unfold zlength; lia).
  assert (LS : 0 <= zlength slack) by (unfold zlength; lia).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanFwrite6a.rclean_of_shz_win m P (zlength s + 1) ltac:(lia) ltac:(lia) SHZ AW) as (RC & _).
  pose proof AW as (_ & N40 & _).
  split; [|exact N40].
  cbn [arg_ok3]. exists slack.
  assert (BY2 : bytes_at asegs m P (zb s ++ Z_to_bv 8 0 :: slack)).
  { replace (zb s ++ Z_to_bv 8 0 :: slack) with ((zb s ++ [Z_to_bv 8 0]) ++ slack) by (rewrite <- app_assoc; reflexivity).
    apply (proj2 (bytes_at_app _ _ _ _ _)). split; [exact BY|].
    rewrite length_app, zb_length. cbn [length].
    replace (P + Z.of_nat (length s + 1)) with (P + zlength s + 1) by (unfold zlength; lia). exact SL. }
  split; [exact BY2|]. split; [exact HF|]. split; [exact PAD|]. split; [lia|]. split; [exact DS|].
  split; [right; lia|]. split; [right; lia|]. split; [right; lia|]. split; [lia|]. split; [exact DD|].
  split; [exact RG|].
  exists (mkRegion P (P + (zlength s + 1)) (64 * (P / 64)) (64 * ((P + (zlength s + 1) + 63) / 64))).
  split; [exact RC|]. split; [unfold inreg; cbn [r_lo r_hi]; lia|].
  unfold rrng; cbn [r_rlo r_rhi]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in WS. exact WS.
Qed.

 
Lemma hsnp_slot_ok : forall RNG m D n lo sp w a, mem_inv asegs m -> A6A_RO_HI <= lo -> AddrAUS.img_hi <= D -> rng_aimg RNG ->
  hsnp_slotA RNG m D n lo sp w a -> arg_ok3 0 0 0 D n RNG m lo sp 0 w a /\ pc_argH RNG m w a.
Proof.
  intros RNG m D n lo sp w a MI HLO HD RIMG H. destruct a as [s|i|u|d|i|u].
  1: { cbn [hsnp_slotA] in H. destruct H as [H|H].
       - assert (A3 : arg_ok3 0 0 0 D n RNG m lo sp 0 w (PL.PA_s s))
           by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6aP.arg_ok3_of_aarg; [exact MI | exact HLO | exact HD | exact RIMG | exact H]).
         split; [exact A3|]. pose proof H as (_ & _ & _ & _ & _ & (_ & N40 & _) & _).
         exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnpH6a.pc_strH_of_arg3 _ _ _ _ _ _ _ _ A3 N40).
       - destruct (arg_ok3_of_hstr _ _ _ _ _ _ _ _ H) as [A3 N40]. split; [exact A3|].
         exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnpH6a.pc_strH_of_arg3 _ _ _ _ _ _ _ _ A3 N40). }
  all: cbn [hsnp_slotA] in H; split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6aP.arg_ok3_of_aarg; eassumption | exact I].
Qed.

Lemma hsnp_slots_ok : forall RNG m D n lo sp slots args, mem_inv asegs m -> A6A_RO_HI <= lo -> AddrAUS.img_hi <= D ->
  rng_aimg RNG -> hsnp_slotsA RNG m D n lo sp slots args ->
  args_ok3 0 0 0 D n RNG m lo sp 0 slots args /\ pc_argsH RNG m slots args.
Proof.
  intros RNG m D n lo sp slots args MI HLO HD RIMG. revert slots.
  induction args as [|a args IH]; intros slots H; [destruct slots; split; exact I|].
  destruct slots as [|w slots]; cbn [hsnp_slotsA args_ok3 pc_argsH] in H |- *; [destruct H|].
  destruct H as [Ha Hr]. destruct (hsnp_slot_ok _ _ _ _ _ _ _ _ MI HLO HD RIMG Ha) as [A1 P1].
  destruct (IH slots Hr) as [A2 P2]. split; split; assumption.
Qed.

 
Lemma hsnp_disj : forall lo sp D n x L, 0 < x -> 1 <= L -> x + L <= 2^47 -> (x + L <= lo \/ sp <= x) ->
  (x + L <= 0 \/ 0 + 232 <= x) -> (x + L <= 0 \/ 0 + 0 <= x) -> (x + L <= 0 \/ 0 + 8 <= x) ->
  (x + L <= D \/ D + n <= x) -> disjoint_from [(lo, sp); (D, D + n)] x L.
Proof. intros lo sp D n x L _ _ _ HS _ _ _ HD. cbn [disjoint_from]. split; [lia|]. split; [lia | exact I]. Qed.

Section SNPSH.
  Hypothesis ICVH : icvsnH_stmt.

  Theorem snprintf_runSH6a_ok : snprintf_runSH6a.
  Proof.
    unfold snprintf_runSH6a. intros until canary.
    intros -> -> -> DST Hn HIMG SHZ AWD FSTR P1 PFX VAA AOK PP FPC ST LO KH SPHI STZ AWS SSP MI ENV FRM SEPD
      RSTK WSS RSTW RIMG RGD WSD.
    unfold SNP6A_STK, VSN6A_STK in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    assert (GLO : AddrAUS.img_hi <= lo) by (unfold KHIGH in KH; lia).
    pose proof (u64s_length stw) as LU. unfold zlength in *.
    remember (bv_unsigned sp - 16480) as lo' eqn:Elo.

    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanFwrite6a.rclean_of_shz_win m D n ltac:(lia) ltac:(lia) SHZ AWD) as (RCD & DHI).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0_shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m lo' 16480 ltac:(lia) ltac:(lia) ltac:(subst lo'; exact STZ)) as STZ'.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanFwrite6a.rclean_of_shz_win m lo' 16480 ltac:(lia) ltac:(lia) STZ' ltac:(subst lo'; exact AWS)) as (RCS & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6aP.pc_str_of_astr _ _ _ _ FSTR) as (PSTR & AHI).
    destruct PFX as (PUP & PAW & PWS).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6aP.rclean_of_win m A6A_PFX 9 ltac:(unfold A6A_PFX; lia) ltac:(lia) PUP PAW) as (RCP & _).
    destruct (hsnp_slots_ok RNG m D n lo (bv_unsigned sp) _ args MI ltac:(unfold A6A_RO_HI; lia) HIMG RIMG AOK) as (AOK3 & PCA).

    pose proof (rclean_shclean _ _ RCD) as SHD0. pose proof (shclean_app_blk _ _ _ _ _ SHD0) as ABD. clear SHD0.
    assert (AW : appW [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { apply appW_cons; [right; exact KH|]. apply appW_cons; [|apply appW_nil]. cbn [fst snd]. cbn [r_lo r_hi] in ABD. clear - ABD. unfold app_blk in ABD. lia. }
    assert (AS : ashsafe [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { apply ashsafe_cons_high; [lia|]. apply ashsafe_cons_high; [lia|]. apply ashsafe_nil. }
    assert (HW : Forall (fun iv => GLOBALS_TOP <= fst iv) [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { unfold GLOBALS_TOP. repeat constructor; cbn [fst]; lia. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.I_vsnprintf_hAP.args_ok3_disjH _ _ _ _ _ _ _ _ _ _ _ _ [(lo, bv_unsigned sp); (D, D + n)]%Z AOK3
                  (fun x L H1 H2 H3 H4 H5 H6 H7 H8 => hsnp_disj _ _ _ _ x L H1 H2 H3 H4 H5 H6 H7 H8)) as PDJ.
    clear ABD.
    destruct SSP as [SSP1 SSP2]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard in SSP1, SSP2.
    pose proof ENV as ENVc. destruct ENVc as (GOT & RIC & SHB & INI & LAY & RMEM & RPV & WCS & RRDc & C1 & C2 & C3 & CKP & C5).
    clear RIC SHB LAY RMEM RPV WCS RRDc C1 C2 C3 CKP C5 GOT.
    pose proof (munch_refl [(lo, bv_unsigned sp); (D, D + n)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.

    zstep.
    carve_frame 96%nat ST.
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    call_sp tryinit_spec.
    all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact KH | exact RIMG | (eapply rng_sub'; [exact RSTK | lia]) | lia
               | match goal with |- ?g => idtac "TRY-OPEN:" g; fail 1 end ].
    zs. if_litF.
    zs. zs. zs. zs. zs.

    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV2;
      pose proof (pc_str_munch _ _ _ _ _ _ PSTR MU WM AW HW) as PSTR2;
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.I_vsnprintf_hAP.pc_argsH_munch _ _ _ _ _ _ PCA MU WM AW PDJ) as PCA2;
      pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS2;
      pose proof (rclean_transport _ _ _ _ RCP MU WM AW) as RCP2;
      pose proof (rclean_transport _ _ _ _ RCD MU WM AW) as RCD2;
      pose proof (args_ok3_frameA _ _ _ _ _ _ _ _ _ AOK3 MU WM AW) as AOK4
    end.

    lazymatch type of FR with rw_cells _ ?mm _ ?cs =>
      pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app asegs mm (bv_unsigned sp + -96) (firstn 7 cs) (skipn 7 cs))
                    ltac:(rewrite firstn_skipn; exact FR))) as FRV;
      change (Z.of_nat (cells_size (firstn 7 cs))) with 56 in FRV;
      change (skipn 7 cs) with [C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] in FRV;
      assert (VAA2 : bytes_at asegs mm (bv_unsigned sp + -40) (u64s ([a3; a4; a5; a6; a7] ++ stw)))
    end.
    { rewrite u64s_app. apply (proj2 (bytes_at_app _ _ _ _ _)). split.
      - pose proof (rw_cells_bytes_at' _ _ _ _ FRV) as B. replace (bv_unsigned sp + -96 + 56) with (bv_unsigned sp + -40) in B by lia.
        exact B.
      - rewrite u64s_length. cbn [length]. replace (bv_unsigned sp + -40 + Z.of_nat (8 * 5)) with (bv_unsigned sp) by lia.
        exact VAA. }
    clear FRV.
    destruct (stk_split asegs _ lo lo' (bv_unsigned sp + -96) PC ltac:(lia)) as [STa STb].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6aP.args_ok3_lsw _ _ _ _ _ _ _ lo lo' (bv_unsigned sp) (bv_unsigned sp + -96) _ _ _ AOK4 ltac:(lia) ltac:(lia) ltac:(lia)) as AOK5.
    assert (RVA : rng RNG (bv_unsigned sp + -40) (8 * zlength ([a3; a4; a5; a6; a7] ++ stw)))
      by (eapply rng_sub'; [exact RSTW | unfold zlength; rewrite length_app; cbn [length]; lia]).
    eapply evtF_cut.
    { eapply (ICVH RNG (mkRegion lo' (lo' + 16480) (64 * (lo' / 64)) (64 * ((lo' + 16480 + 63) / 64)))
                       (mkRegion A6A_PFX (A6A_PFX + 9) (64 * (A6A_PFX / 64)) (64 * ((A6A_PFX + 9 + 63) / 64)))
                       (mkRegion D (D + n) (64 * (D / 64)) (64 * ((D + n + 63) / 64))))
        with (D := D) (n := n) (A := A) (VA := bv_unsigned sp + -40) (junk := junk) (fmt := fmt)
             (slots := [a3; a4; a5; a6; a7] ++ stw) (args := args) (ps := ps) (r := r) (lo := lo') (canary := canary).
      all: unfold ICVSN_DEPTH, STATIC_SPLIT, GLOBALS_TOP, A6A_RO_HI, A6A_PFX, inreg, rrng in *; cbn [r_lo r_hi r_rlo r_rhi].
      all: rewrite ?unsigned_lit by lia.
      all: first [ reflexivity | exact DST | exact PSTR2 | exact P1 | exact PP | exact FPC | exact VAA2 | exact PCA2 | exact AOK5
                 | exact STb | exact FRM | exact ENV2 | exact RCS2 | exact RCP2 | exact RCD2 | exact RIMG | exact RGD | exact RVA
                 | (unfold ssp_cells; split; eassumption)
                 | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in *; subst lo'; first [exact WSS | exact PWS | exact WSD])
                 | (eapply rng_sub'; [exact RSTK | lia]) | (unfold KHIGH in *; lia) | lia
                 | (unfold zlength in *; rewrite length_app; cbn [length]; lia)
                 | eassumption
                 | match goal with |- ?g => idtac "ICVSNH-OPEN:" g; fail 1 end ]. }
    clear AOK5 AOK4 VAA2 ENV2 PSTR2 PCA2 RCS2 RCP2 RCD2.
    cbv beta. intros ms' P. unfold icvsn_post, vsnA_post in P. cbv zeta in P. rewrite ?unsigned_lit in P by lia.
    destruct P as (z5 & z6 & z7 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & z28 & z29 & z30 & z31 & Ft & fc' & junk' & m4 & -> &
                   MUc & WMc & MI4 & FRM' & FOK & ST4 & SSP4 & DST4).

    try clear AOK3. try clear AOK. try clear PCA. try clear PDJ. try clear PSTR. try clear FSTR. try clear RCS. try clear RCP. try clear RCD.
    try clear AW. try clear AS. try clear HW. try clear SHZ. try clear AWD. try clear STZ'. try clear STZ. try clear AWS.
    try clear PUP. try clear PAW. try clear PWS. try clear ENV. try clear P1. try clear PP. try clear FPC. try clear VAA.
    try clear DST. try clear SSP1. try clear SSP2. try clear FRM. try clear MI.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m4 MUc WMc; clear MUc WMc end.
    fix_ret.

    assert (ST5 : stk asegs m4 lo (bv_unsigned sp + -96)) by (eapply stk_merge; [exact STa | exact ST4 | lia]).
    clear STa ST4.
    zs. zs. zs. zs. zs. zs.
    release_frame FR ST5 (bv_unsigned sp).
    try replace (bv_unsigned sp + -96 + 96)%Z with (bv_unsigned sp) by lia. rewrite ?(Z_to_bv_bv_unsigned sp).
    apply evtF_done. unfold snp6a_post. cbv zeta. repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [eassumption|]. split; [exact MI4|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [eassumption|]. split; [exact SSP4|]. exact DST4.
  Qed.
End SNPSH.

Theorem snprintf_runSH6a_proof : snprintf_runSH6a.
Proof. exact (snprintf_runSH6a_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.I_vsnprintf_hAP.icvsnH_proof). Qed.

End CANSESH.
