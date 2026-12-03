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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSnp6aP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_vsnprintf_hA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

Section CANSECH. Context {rc : runConstT}.
Notation mem := (word -> option byte).



Definition aarg_okH (RNG : footprint) (m : mem) (D n lo sp : Z) (w : word) (a : PL.parg) : Prop :=
  match a with
  | PL.PA_s s => arg_ok3 0 0 0 D n RNG m lo sp 0 w a /\ zlength s + 1 <= 2^40
  | _ => aarg_ok RNG m w a
  end.
Fixpoint aargs_okH (RNG : footprint) (m : mem) (D n lo sp : Z) (slots : list word) (args : list PL.parg) : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with
                  | [] => False
                  | w :: slots' => aarg_okH RNG m D n lo sp w a /\ aargs_okH RNG m D n lo sp slots' args'
                  end
  end.

 
Definition vsnprintf_runH6a : Prop :=
  forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list PL.parg)
         (ps : list (list Z)) (r : Z) (lo : Z) (canary : word),
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells asegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 -> AddrAUS.img_hi <= D ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m D n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m D n ->
    astr_ok RNG m A fmt -> PL.pass1_ok (fmt ++ [0]) = true -> pfx_ok RNG m ->
    bytes_at asegs m VA (u64s slots) -> aargs_okH RNG m D n lo (bv_unsigned sp) slots args ->
    PL.printf_pieces (fmt ++ [0]) args = Some (ps, r) -> PL.fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - VSN6A_STK -> KHIGH <= lo -> bv_unsigned sp < 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (bv_unsigned sp) VSN6A_STK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (bv_unsigned sp - VSN6A_STK) VSN6A_STK ->
    ssp_cells m canary -> mem_inv asegs m -> ashenv m -> frm0 fc ->
    (D + n <= lo \/ bv_unsigned sp <= D) ->
    0 <= VA -> VA + 8 * zlength slots <= 2^47 -> bv_unsigned sp <= VA ->
    (D + n <= VA \/ VA + 8 * zlength slots <= D) ->
    rng RNG lo (bv_unsigned sp - lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG (bv_unsigned sp - VSN6A_STK) VSN6A_STK ->
    rng_aimg RNG -> rng RNG D n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG D n -> rng RNG VA (8 * zlength slots) ->
    evtF asegs RNG (snp6a_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A6A_VSNPRINTF_TR) fc None m (seg_rom asegs)).

 
Lemma pc_strH_of_arg3 : forall RNG m D DS lo sp w s,
  arg_ok3 0 0 0 D DS RNG m lo sp 0 w (PL.PA_s s) -> zlength s + 1 <= 2^40 -> pc_strH RNG m (bv_unsigned w) s.
Proof.
  intros RNG m D DS lo sp w s H HB. cbn [arg_ok3] in H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D2 & D3 & D4 & D5 & D6 & RG & r & RC & IR & RR).
  set (P := bv_unsigned w) in *.
  assert (L0 : 0 <= zlength s) by (unfold zlength; lia).
  assert (LS : 0 <= zlength slack) by (unfold zlength; lia).
  assert (BY2 : bytes_at asegs m P ((zb s ++ [Z_to_bv 8 0]) ++ slack))
    by (rewrite <- app_assoc; exact BY).
  destruct (proj1 (bytes_at_app _ _ _ _ _) BY2) as [BYa _].
  destruct RC as [SH _]. unfold inreg in IR.
  split; [exact BYa|]. split; [exact HF|]. split; [lia|]. split; [lia|]. split.
  - exists (r_rlo r), (r_rhi r). split.
    + eapply shclean_sub; [exact SH | lia | lia | lia].
    + exact RR.
  - split; [eapply rng_sub'; [exact RG | lia] | exact HB].
Qed.

Lemma pc_argsH_of_aargsH : forall RNG m D DS lo sp slots args,
  aargs_okH RNG m D DS lo sp slots args -> pc_argsH RNG m slots args.
Proof.
  intros RNG m D DS lo sp slots args. revert slots. induction args as [|a args IH]; intros slots H; [destruct slots; exact I|].
  destruct slots as [|w slots]; cbn [aargs_okH pc_argsH] in H |- *; [destruct H|].
  destruct H as [Ha Hr]. split; [|exact (IH _ Hr)].
  destruct a; cbn [aarg_okH pc_argH] in *; try exact I.
  destruct Ha as [Ha HB]. exact (pc_strH_of_arg3 _ _ _ _ _ _ _ _ Ha HB).
Qed.

Lemma args_ok3_of_aargsH : forall RNG m D DS lo sp slots args,
  aargs_okH RNG m D DS lo sp slots args -> args_ok3 0 0 0 D DS RNG m lo sp 0 slots args.
Proof.
  intros RNG m D DS lo sp slots args. revert slots. induction args as [|a args IH]; intros slots H; [destruct slots; exact I|].
  destruct slots as [|w slots]; cbn [aargs_okH args_ok3] in H |- *; [destruct H|].
  destruct H as [Ha Hr]. split; [|exact (IH _ Hr)].
  destruct a as [s|i|u|d|i|u]; cbn [aarg_okH aarg_ok arg_ok3] in Ha |- *; try exact Ha.
  1: exact (proj1 Ha).
  destruct Ha.
Qed.

Section SNPPH.
  Hypothesis ICVH : icvsnH_stmt.

  Theorem vsnprintf_runH6a_ok : vsnprintf_runH6a.
  Proof.
    unfold vsnprintf_runH6a. intros until canary.
    intros -> -> -> -> DST Hn HIMG SHZ AWD FSTR P1 PFX VAA AOK PP FPC ST LO KH SPHI STZ AWS SSP MI ENV FRM SEPD VA0 VAHI HVA SEPDV
      RSTK WSS RIMG RGD WSD RGVA.
    unfold VSN6A_STK in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    assert (GLO : AddrAUS.img_hi <= lo) by (unfold KHIGH in KH; lia).
    remember (bv_unsigned sp - 16384) as lo' eqn:Elo.
    destruct (stk_split asegs m lo lo' (bv_unsigned sp) ST ltac:(lia)) as [STa STb].

    destruct (AsanFwrite6a.rclean_of_shz_win m D n ltac:(lia) ltac:(lia) SHZ AWD) as (RCD & DHI).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0_shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m lo' 16384 ltac:(lia) ltac:(lia) ltac:(subst lo'; exact STZ)) as STZ'.
    destruct (AsanFwrite6a.rclean_of_shz_win m lo' 16384 ltac:(lia) ltac:(lia) STZ' ltac:(subst lo'; exact AWS)) as (RCS & _).
    destruct (CalleeSnp6aP.pc_str_of_astr _ _ _ _ FSTR) as (PSTR & AHI).
    destruct PFX as (PUP & PAW & PWS).
    destruct (CalleeSnp6aP.rclean_of_win m A6A_PFX 9 ltac:(unfold A6A_PFX; lia) ltac:(lia) PUP PAW) as (RCP & _).
    pose proof (pc_argsH_of_aargsH _ _ _ _ _ _ _ _ AOK) as PCA.
    pose proof (CalleeSnp6aP.args_ok3_lsw _ _ _ _ _ _ _ lo lo' (bv_unsigned sp) (bv_unsigned sp) _ _ _
                  (args_ok3_of_aargsH _ _ _ _ _ _ _ _ AOK) ltac:(lia) ltac:(lia) ltac:(lia)) as AOK3.

    zstep.
    eapply evtF_mono.
    { eapply (ICVH RNG (mkRegion lo' (lo' + 16384) (64 * (lo' / 64)) (64 * ((lo' + 16384 + 63) / 64)))
                       (mkRegion A6A_PFX (A6A_PFX + 9) (64 * (A6A_PFX / 64)) (64 * ((A6A_PFX + 9 + 63) / 64)))
                       (mkRegion D (D + n) (64 * (D / 64)) (64 * ((D + n + 63) / 64))))
        with (D := D) (n := n) (A := A) (VA := VA) (junk := junk) (fmt := fmt) (slots := slots) (args := args) (ps := ps) (r := r)
             (lo := lo') (canary := canary).
      all: unfold ICVSN_DEPTH, STATIC_SPLIT, GLOBALS_TOP, A6A_RO_HI, A6A_PFX, inreg, rrng in *; cbn [r_lo r_hi r_rlo r_rhi].
      all: first [ reflexivity | exact DST | exact PSTR | exact P1 | exact PP | exact FPC | exact VAA | exact PCA | exact AOK3
                 | exact STb | exact SSP | exact MI | exact FRM | exact ENV | exact RCS | exact RCP | exact RCD | exact RIMG | exact RGVA | exact RGD
                 | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in *; subst lo'; first [exact WSS | exact PWS | exact WSD])
                 | (eapply rng_sub'; [exact RSTK | lia]) | (unfold KHIGH in *; lia) | lia
                 | match goal with |- ?g => idtac "ICVSNH-OPEN:" g; fail 1 end ]. }
    cbv beta. intros ms' P. unfold icvsn_post, vsnA_post in P. unfold snp6a_post. cbv zeta in *.
    destruct P as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & junk' & m' & -> &
                   MU' & WM' & MI' & FRM' & FOK & ST' & SSP' & DST').
    exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, Ft, fc', junk', m'.
    split; [reflexivity|].
    split. { eapply munch_weaken; [|exact MU']. unfold sub_fp; intros x Hx; cbn [outside] in Hx |- *; lia. }
    split; [exact WM'|]. split; [exact MI'|]. split; [exact FRM'|]. split; [exact FOK|].
    split. { eapply stk_merge; [ | exact ST' | lia].
             eapply stk_transport_disjoint; [exact STa | exact MU' | exact WM' | cbn [disjoint_from]; lia]. }
    split; [exact SSP' | exact DST'].
  Qed.
End SNPPH.

End CANSECH.
