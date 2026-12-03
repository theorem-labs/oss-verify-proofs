(*                      (                     , owner;                    /        (CalleeSnp6aP) /       ; the VSN cone top over the placed AU CalleeSnp6a; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/D6A/CalleeSnp6aP.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                 (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0 (r14); no FrameShA; word sweep of its d_ words on both ELFs (                    ;                   ): it names no AddrAU.d_ word (0 EQUAL, 0 RELOC, 0 DIFFERENT). The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                         (claim              , phase 3 VSN; RULING     names kept): r2 port of the 11-15        
   D17b/D6A/CalleeSnp6aP.v (replay-free) to D17b/DUA/Tr2/D6A/CalleeSnp6aP.v = relabel_a1 + repath_a1 (0 symbol + offset
   relabels) and, by meaning (                  +                    , map                                    ), the
   leftover literals by the names F_printf_iface's port gave them (           approved        the FILE window, buffer floor and printf
   prefix names; AddrAU.img_lo / AddrAU.img_hi are by meaning, reported to                  ): image high AddrAU.img_hi (as the placed F_stdout_write states it in a statement).
   Speed (    ), proofs only: the `do 16 zs` / `do 6 zs` / `do 5 zs` sentences are single steps, and before
   snprintf_run6a_ok's post-call transport the dead pre-call memory facts are cleared. *)
(* mmap-port ((d), printf on ASan): D6A/CalleeSnp6a's vsnprintf_run6a and snprintf_run6a (      ) from the AsanW walk:
   the trampolines' `j`, ___interceptor_snprintf (frame 96: va_start over a3 .. a7 and the caller's stack words,
   TryAsanInitFromRtl), and ___interceptor_vsnprintf (AsanW/I_vsnprintf_snA, under printf_common's contract
   AsanW/I_printf_commonG.pcg_stmt, a section hypothesis here). The statements' premises become the walk's: astr_ok
   and pfx_ok give clean regions (their 64-aligned hulls, as D6A/AsanFwrite6a.rclean_of_shz_win does for shz), aargs_ok
   gives pc_args and printf_core's args_ok3 (the word strnlen reads past a %s argument's NUL is read-only image data:
   D6A/RoBytes6a), and the stack window the walk uses is the VSN6A_STK bytes below sp. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode SysStep Arr FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import StdioFiles Stdio_kit AImg MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow SysStepF ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a Callee6a CalleeF6a AsanMemset6a AsanFwrite6a RoBytes6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeSnp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_iface F_printf_iface3 F_tryinit I_printf_commonG F_vsnprintf_snA I_vsnprintf_snA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_snfileA F_sn_writeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_syscalls ABytes I_pcgWalk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
(* the evtF closed-branch step (Common.Stdio_pure's if_lit, in scope here, is evt's) *)
Local Ltac if_litF :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.

Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Module MS6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanMemset6a.
Module RB6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RoBytes6a.

Section CANSEC1. Context {rc : runConstT}.
Notation mem := (word -> option byte).

(** a clean region from unpoisoned bytes and asan_win: their 64-aligned hull *)
Lemma rclean_of_win : forall m P n, 0 <= P -> 0 < n -> unpoisoned m P (P + n) -> Callee6a.asan_win m P n ->
  rclean m (mkRegion P (P + n) (64 * (P / 64)) (64 * ((P + n + 63) / 64))) /\ P + n + 8 <= 2 ^ 47.
Proof.
  intros m P n H0 Hn UP (AMR & NSZ & WIN).
  pose proof AMR as AMR'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AMR'.
  destruct (MS6.am_win m P n H0 Hn ltac:(lia) WIN) as (HULL & WR).
  split; [|lia].
  unfold rclean. cbn [r_lo r_hi r_rlo r_rhi]. split; [|lia].
  unfold shclean. split; [exact UP|split; [exact HULL|split; [exact WR|]]].
  apply MS6.am_app_blk; [lia | exact AMR].
Qed.

Lemma pc_str_of_astr : forall RNG m a s, astr_ok RNG m a s -> pc_str RNG m a s /\ a + zlength s + 8 <= A6A_RO_HI.
Proof.
  intros RNG m a s (BY & HF & A0 & AH & UP & AW & WS). unfold A6A_RO_HI in *.
  assert (L0 : 0 <= zlength s) by (unfold zlength; lia).
  destruct (rclean_of_win m a (zlength s + 1) ltac:(lia) ltac:(lia) ltac:(replace (a + (zlength s + 1)) with (a + zlength s + 1) by lia; exact UP) AW) as (RC & _).
  split; [|exact AH].
  split; [exact BY|]. split; [exact HF|]. split; [exact A0|]. split; [unfold GLOBALS_TOP; lia|].
  exists (64 * (a / 64)), (64 * ((a + (zlength s + 1) + 63) / 64)). split.
  - destruct RC as [SH _]. cbn [r_lo r_hi r_rlo r_rhi] in SH. replace (a + zlength s + 1) with (a + (zlength s + 1)) by lia. exact SH.
  - unfold CalleeF6a.win_shad_rng in WS. exact WS.
Qed.

Lemma pc_args_of_aargs : forall RNG m slots args, aargs_ok RNG m slots args -> pc_args RNG m slots args.
Proof.
  intros RNG m slots args. revert slots. induction args as [|a args IH]; intros slots H; [destruct slots; exact I|].
  destruct slots as [|w slots]; cbn [aargs_ok pc_args] in H |- *; [destruct H|].
  destruct H as [Ha Hr]. split; [|exact (IH _ Hr)].
  destruct a; cbn [aarg_ok pc_arg] in *; try exact I. exact (proj1 (pc_str_of_astr _ _ _ _ Ha)).
Qed.

(** printf_core's view of the arguments: a %s string in the read-only image with the rest of its aligned word *)
Lemma arg_ok3_of_aarg : forall RNG m D DS lo sp w a, mem_inv asegs m -> A6A_RO_HI <= lo -> AddrAU.img_hi <= D ->
  rng_aimg RNG -> aarg_ok RNG m w a -> arg_ok3 0 0 0 D DS RNG m lo sp 0 w a.
Proof.
  intros RNG m D DS lo sp w a MI HLO HD RIMG H. destruct a as [s|i|u|d|i|u]; cbn [aarg_ok arg_ok3] in H |- *; try exact H.
  2:{ destruct H. }
  pose proof H as (BY & HF & A0 & AH & UP & AW & WS). unfold A6A_RO_HI in *.
  set (P := bv_unsigned w) in *.
  assert (L0 : 0 <= zlength s) by (unfold zlength; lia).
  set (k := (- (P + zlength s + 1)) mod 8).
  assert (Hk : 0 <= k < 8) by (subst k; apply Z.mod_pos_bound; lia).
  destruct (RB6.bytes_at_img m (Z.to_nat k) (P + zlength s + 1) MI ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia)) as (slack & SL & LS).
  exists slack.
  assert (BY2 : bytes_at asegs m P (zb s ++ Z_to_bv 8 0 :: slack)).
  { replace (zb s ++ Z_to_bv 8 0 :: slack) with ((zb s ++ [Z_to_bv 8 0]) ++ slack) by (rewrite <- app_assoc; reflexivity).
    apply (proj2 (bytes_at_app _ _ _ _ _)). split; [exact BY|].
    rewrite length_app, zb_length. cbn [length]. replace (P + Z.of_nat (length s + 1)) with (P + zlength s + 1) by (unfold zlength; lia). exact SL. }
  destruct (rclean_of_win m P (zlength s + 1) ltac:(lia) ltac:(lia) ltac:(replace (P + (zlength s + 1)) with (P + zlength s + 1) by lia; exact UP) AW) as (RC & _).
  assert (ZS : zlength slack = k) by (unfold zlength; rewrite LS, Z2Nat.id by lia; reflexivity).
  split; [exact BY2|]. split; [exact HF|].
  rewrite ZS. split; [lia|]. split; [lia|]. split; [left; lia|]. split; [right; lia|]. split; [right; lia|]. split; [right; lia|].
  split; [lia|]. split; [left; lia|].
  split; [eapply rng_sub'; [exact RIMG | lia]|].
  exists (mkRegion P (P + (zlength s + 1)) (64 * (P / 64)) (64 * ((P + (zlength s + 1) + 63) / 64))).
  split; [exact RC|]. split; [unfold inreg; cbn [r_lo r_hi]; lia|].
  unfold rrng; cbn [r_rlo r_rhi]. unfold CalleeF6a.win_shad_rng in WS. exact WS.
Qed.

Lemma args_ok3_of_aargs : forall RNG m D DS lo sp slots args, mem_inv asegs m -> A6A_RO_HI <= lo -> AddrAU.img_hi <= D ->
  rng_aimg RNG -> aargs_ok RNG m slots args -> args_ok3 0 0 0 D DS RNG m lo sp 0 slots args.
Proof.
  intros RNG m D DS lo sp slots args MI HLO HD RIMG. revert slots. induction args as [|a args IH]; intros slots H; [destruct slots; exact I|].
  destruct slots as [|w slots]; cbn [aargs_ok args_ok3] in H |- *; [destruct H|].
  destruct H as [Ha Hr]. split; [eapply arg_ok3_of_aarg; eassumption | exact (IH _ Hr)].
Qed.

(** args_ok3 with a higher lo and a lower sp *)
Lemma arg_ok3_lsw : forall Fp B BS D DS RNG m lo lo' sp sp' ap w a,
  arg_ok3 Fp B BS D DS RNG m lo sp ap w a -> lo <= lo' -> sp' <= sp -> lo' <= sp' -> arg_ok3 Fp B BS D DS RNG m lo' sp' ap w a.
Proof.
  intros Fp B BS D DS RNG m lo lo' sp sp' ap w a H H1 H2 H3. destruct a as [s|i|u|d|i|u]; cbn in H |- *; try exact H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D2 & D3 & D4 & D5 & D6 & RG & RR). exists slack.
  repeat (split; [first [assumption | lia]|]). exact RR.
Qed.
Lemma args_ok3_lsw : forall Fp B BS D DS RNG m lo lo' sp sp' ap ws args,
  args_ok3 Fp B BS D DS RNG m lo sp ap ws args -> lo <= lo' -> sp' <= sp -> lo' <= sp' -> args_ok3 Fp B BS D DS RNG m lo' sp' ap ws args.
Proof.
  intros Fp B BS D DS RNG m lo lo' sp sp' ap ws args. revert ws. induction args as [|a args IH]; intros ws H H1 H2 H3; [destruct ws; exact I|].
  cbn [args_ok3] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [Ha Hr].
  split; [eapply arg_ok3_lsw; eassumption | apply IH; assumption].
Qed.

Section SNPP.
  Hypothesis PCG : pcg_stmt.

  Theorem vsnprintf_run6a_ok : vsnprintf_run6a.
  Proof.
    unfold vsnprintf_run6a. intros until canary.
    intros -> -> -> -> DST Hn HIMG SHZ AWD FSTR P1 PFX VAA AOK PP FPC ST LO KH SPHI STZ AWS SSP MI ENV FRM SEPD VA0 VAHI HVA SEPDV
      RSTK WSS RIMG RGD WSD RGVA.
    unfold VSN6A_STK in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    assert (GLO : AddrAU.img_hi <= lo) by (unfold KHIGH in KH; lia).
    remember (bv_unsigned sp - 16384) as lo' eqn:Elo.
    destruct (stk_split asegs m lo lo' (bv_unsigned sp) ST ltac:(lia)) as [STa STb].
    (* the regions: the destination, the stack window, musl's prefix string *)
    destruct (AsanFwrite6a.rclean_of_shz_win m D n ltac:(lia) ltac:(lia) SHZ AWD) as (RCD & DHI).
    pose proof (ShadowA.shz0_shz Segs6a.s6a_segs m lo' 16384 ltac:(lia) ltac:(lia) ltac:(subst lo'; exact STZ)) as STZ'.
    destruct (AsanFwrite6a.rclean_of_shz_win m lo' 16384 ltac:(lia) ltac:(lia) STZ' ltac:(subst lo'; exact AWS)) as (RCS & _).
    destruct (pc_str_of_astr _ _ _ _ FSTR) as (PSTR & AHI).
    destruct PFX as (PUP & PAW & PWS).
    destruct (rclean_of_win m A6A_PFX 9 ltac:(unfold A6A_PFX; lia) ltac:(lia) PUP PAW) as (RCP & _).
    pose proof (pc_args_of_aargs _ _ _ _ AOK) as PCA.
    pose proof (args_ok3_of_aargs RNG m D n lo' (bv_unsigned sp) slots args MI ltac:(unfold A6A_RO_HI; lia) HIMG RIMG AOK) as AOK3.
    (* the trampoline's j *)
    zstep.
    eapply evtF_mono.
    { eapply (icvsn_proof PCG RNG (mkRegion lo' (lo' + 16384) (64 * (lo' / 64)) (64 * ((lo' + 16384 + 63) / 64)))
                                  (mkRegion A6A_PFX (A6A_PFX + 9) (64 * (A6A_PFX / 64)) (64 * ((A6A_PFX + 9 + 63) / 64)))
                                  (mkRegion D (D + n) (64 * (D / 64)) (64 * ((D + n + 63) / 64))))
        with (D := D) (n := n) (A := A) (VA := VA) (junk := junk) (fmt := fmt) (slots := slots) (args := args) (ps := ps) (r := r)
             (lo := lo') (canary := canary).
      all: unfold ICVSN_DEPTH, STATIC_SPLIT, GLOBALS_TOP, A6A_RO_HI, A6A_PFX, inreg, rrng in *; cbn [r_lo r_hi r_rlo r_rhi].
      all: first [ reflexivity | exact DST | exact PSTR | exact P1 | exact PP | exact FPC | exact VAA | exact PCA | exact AOK3
                 | exact STb | exact SSP | exact MI | exact FRM | exact ENV | exact RCS | exact RCP | exact RCD | exact RIMG | exact RGVA | exact RGD
                 | (unfold CalleeF6a.win_shad_rng in *; subst lo'; first [exact WSS | exact PWS | exact WSD])
                 | (eapply rng_sub'; [exact RSTK | lia]) | (unfold KHIGH in *; lia) | lia
                 | match goal with |- ?g => idtac "ICVSN-OPEN:" g; fail 1 end ]. }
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

  Theorem snprintf_run6a_ok : snprintf_run6a.
  Proof.
    unfold snprintf_run6a. intros until canary.
    intros -> -> -> DST Hn HIMG SHZ AWD FSTR P1 PFX VAA AOK PP FPC ST LO KH SPHI STZ AWS SSP MI ENV FRM SEPD
      RSTK WSS RSTW RIMG RGD WSD.
    unfold SNP6A_STK, VSN6A_STK in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    assert (GLO : AddrAU.img_hi <= lo) by (unfold KHIGH in KH; lia).
    pose proof (u64s_length stw) as LU. unfold zlength in *.
    remember (bv_unsigned sp - 16480) as lo' eqn:Elo.
    (* the regions *)
    destruct (AsanFwrite6a.rclean_of_shz_win m D n ltac:(lia) ltac:(lia) SHZ AWD) as (RCD & DHI).
    pose proof (ShadowA.shz0_shz Segs6a.s6a_segs m lo' 16480 ltac:(lia) ltac:(lia) ltac:(subst lo'; exact STZ)) as STZ'.
    destruct (AsanFwrite6a.rclean_of_shz_win m lo' 16480 ltac:(lia) ltac:(lia) STZ' ltac:(subst lo'; exact AWS)) as (RCS & _).
    destruct (pc_str_of_astr _ _ _ _ FSTR) as (PSTR & AHI).
    destruct PFX as (PUP & PAW & PWS).
    destruct (rclean_of_win m A6A_PFX 9 ltac:(unfold A6A_PFX; lia) ltac:(lia) PUP PAW) as (RCP & _).
    pose proof (pc_args_of_aargs _ _ _ _ AOK) as PCA.
    pose proof (args_ok3_of_aargs RNG m D n lo (bv_unsigned sp) _ args MI ltac:(unfold A6A_RO_HI; lia) HIMG RIMG AOK) as AOK3.
    (* the windows *)
    pose proof (rclean_shclean _ _ RCD) as SHD0. pose proof (shclean_app_blk _ _ _ _ _ SHD0) as ABD. clear SHD0.
    assert (AW : appW [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { apply appW_cons; [right; exact KH|]. apply appW_cons; [|apply appW_nil]. cbn [fst snd]. cbn [r_lo r_hi] in ABD. clear - ABD. unfold app_blk in ABD. lia. }
    assert (AS : ashsafe [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { apply ashsafe_cons_high; [lia|]. apply ashsafe_cons_high; [lia|]. apply ashsafe_nil. }
    assert (HW : Forall (fun iv => GLOBALS_TOP <= fst iv) [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { unfold GLOBALS_TOP. repeat constructor; cbn [fst]; lia. }
    clear ABD.
    destruct SSP as [SSP1 SSP2]. unfold F_syscalls.got_ssp, F_syscalls.ssp_guard in SSP1, SSP2.
    pose proof ENV as ENVc. destruct ENVc as (GOT & RIC & SHB & INI & LAY & RMEM & RPV & WCS & RRDc & C1 & C2 & C3 & CKP & C5).
    clear RIC SHB LAY RMEM RPV WCS RRDc C1 C2 C3 CKP C5 GOT.
    pose proof (munch_refl [(lo, bv_unsigned sp); (D, D + n)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    (* the trampoline's j; ___interceptor_snprintf's frame and va_start *)
    zstep.
    carve_frame 96%nat ST.
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    call_sp tryinit_spec.
    all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact KH | exact RIMG | (eapply rng_sub'; [exact RSTK | lia]) | lia
               | match goal with |- ?g => idtac "TRY-OPEN:" g; fail 1 end ].
    zs. if_litF.
    zs. zs. zs. zs. zs.
    (* ___interceptor_vsnprintf(D, n, fmt, &va) *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV2;
      pose proof (pc_str_munch _ _ _ _ _ _ PSTR MU WM AW HW) as PSTR2;
      pose proof (pc_args_munch _ _ _ _ _ _ PCA MU WM AW HW) as PCA2;
      pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS2;
      pose proof (rclean_transport _ _ _ _ RCP MU WM AW) as RCP2;
      pose proof (rclean_transport _ _ _ _ RCD MU WM AW) as RCD2;
      pose proof (args_ok3_frameA _ _ _ _ _ _ _ _ _ AOK3 MU WM AW) as AOK4
    end.
    (* the va area: a3 .. a7 in the frame at sp - 40, then the caller's stack words at sp *)
    lazymatch type of FR with rw_cells _ ?mm _ ?cs =>
      pose proof (proj2 (proj1 (ABytes.rw_cells_app asegs mm (bv_unsigned sp + -96) (firstn 7 cs) (skipn 7 cs))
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
    pose proof (args_ok3_lsw _ _ _ _ _ _ _ lo lo' (bv_unsigned sp) (bv_unsigned sp + -96) _ _ _ AOK4 ltac:(lia) ltac:(lia) ltac:(lia)) as AOK5.
    assert (RVA : rng RNG (bv_unsigned sp + -40) (8 * zlength ([a3; a4; a5; a6; a7] ++ stw)))
      by (eapply rng_sub'; [exact RSTW | unfold zlength; rewrite length_app; cbn [length]; lia]).
    eapply evtF_cut.
    { eapply (icvsn_proof PCG RNG (mkRegion lo' (lo' + 16480) (64 * (lo' / 64)) (64 * ((lo' + 16480 + 63) / 64)))
                                  (mkRegion A6A_PFX (A6A_PFX + 9) (64 * (A6A_PFX / 64)) (64 * ((A6A_PFX + 9 + 63) / 64)))
                                  (mkRegion D (D + n) (64 * (D / 64)) (64 * ((D + n + 63) / 64))))
        with (D := D) (n := n) (A := A) (VA := bv_unsigned sp + -40) (junk := junk) (fmt := fmt)
             (slots := [a3; a4; a5; a6; a7] ++ stw) (args := args) (ps := ps) (r := r) (lo := lo') (canary := canary).
      all: unfold ICVSN_DEPTH, STATIC_SPLIT, GLOBALS_TOP, A6A_RO_HI, A6A_PFX, inreg, rrng in *; cbn [r_lo r_hi r_rlo r_rhi].
      all: rewrite ?unsigned_lit by lia.
      all: first [ reflexivity | exact DST | exact PSTR2 | exact P1 | exact PP | exact FPC | exact VAA2 | exact PCA2 | exact AOK5
                 | exact STb | exact FRM | exact ENV2 | exact RCS2 | exact RCP2 | exact RCD2 | exact RIMG | exact RGD | exact RVA
                 | (unfold ssp_cells; split; eassumption)
                 | (unfold CalleeF6a.win_shad_rng in *; subst lo'; first [exact WSS | exact PWS | exact WSD])
                 | (eapply rng_sub'; [exact RSTK | lia]) | (unfold KHIGH in *; lia) | lia
                 | (unfold zlength in *; rewrite length_app; cbn [length]; lia)
                 | eassumption
                 | match goal with |- ?g => idtac "ICVSN-OPEN:" g; fail 1 end ]. }
    clear AOK5 AOK4 VAA2 ENV2 PSTR2 PCA2 RCS2 RCP2 RCD2.
    cbv beta. intros ms' P. unfold icvsn_post, vsnA_post in P. cbv zeta in P. rewrite ?unsigned_lit in P by lia.
    destruct P as (z5 & z6 & z7 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & z28 & z29 & z30 & z31 & Ft & fc' & junk' & m4 & -> &
                   MUc & WMc & MI4 & FRM' & FOK & ST4 & SSP4 & DST4).
    (* r2 speed (    ): pre-call memory facts the rest of the proof does not use are cleared before the transport, which
       otherwise carries each across the call with a whole-context lia (3.2 s in one sentence) *)
    try clear AOK3. try clear AOK. try clear PCA. try clear PSTR. try clear FSTR. try clear RCS. try clear RCP. try clear RCD.
    try clear AW. try clear AS. try clear HW. try clear SHZ. try clear AWD. try clear STZ'. try clear STZ. try clear AWS.
    try clear PUP. try clear PAW. try clear PWS. try clear ENV. try clear P1. try clear PP. try clear FPC. try clear VAA.
    try clear DST. try clear SSP1. try clear SSP2. try clear FRM. try clear MI.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m4 MUc WMc; clear MUc WMc end.
    fix_ret.
    (* the epilogue: ld ra, s0, s1, s2; add sp,sp,96; ret *)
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
End SNPP.

(** with printf_common's contract proved (AsanW/I_pcgWalk.pcg_proof) *)
Theorem vsnprintf_run6a_proof : vsnprintf_run6a.
Proof. exact (vsnprintf_run6a_ok I_pcgWalk.pcg_proof). Qed.
Theorem snprintf_run6a_proof : snprintf_run6a.
Proof. exact (snprintf_run6a_ok I_pcgWalk.pcg_proof). Qed.

End CANSEC1.
