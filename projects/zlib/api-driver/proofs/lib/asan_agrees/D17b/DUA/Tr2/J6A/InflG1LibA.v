(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (1 next, 1 index) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1LibA.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* G1 relation library (pc-inflate,           , zlib 1.4 port of mmap-port's G1 slice): BYTE COPIES of four small
   lemmas the G1 relation texts (InflG1TdA6, InflG1ChA5, InflG1ChA7) use, so that those texts no longer import the
   whole texts they live in (whose 1.4 ports are still under way by their owners). Statements and proofs are copied
   unchanged; only the section scaffolding is reduced to what each lemma uses.
   - RGA_of_pinvc: J6A/InflA_ClR11a.v (          's; md5                                  in mmap-port/t1/mgA-mp1);
   - LXA_hbad: J6A/InflGzHdA10.v (mmap-port's; md5                                 );
   - lmemA_in_at: J6A/InflGzExlA9.v (mmap-port's; md5                                 );
   - gloop: J6A/InflGzTmA2.v (mmap-port's; md5                                 ).
   (InflGzHdA12.mfA_stk is already copied in mmap-port's J6A/InflGzLibA.) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                LiaTuning cleanup pass off in this file *)

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** InflA_ClR11a (Section Go, Proof using.): the C locals' and the input's bounds, from pinvc *)
Section Go.
  Variable v : icvA.
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v).

  (** the C locals' and the input's bounds, from pinvc (HNE-2 A7: next past the pad, from the arm's entry) *)
  Lemma RGA_of_pinvc : forall w, pinvc NI NO WN TOT0 w -> 0 <= ir_next (w_r w) -> RGA v w.
  Proof using.
    intros w P N4. destruct P as (_ & LR & _). unfold LRNGq in LR. cbv zeta in LR.
    destruct LR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rn & Rh & Rnh & Rp & Rl & Rpl & _ & _ & _ & Rb
                    & Rho & Rin & _).
    unfold RGA. cbv zeta.
    refine (conj N4 (conj Rh (conj Rnh (conj Rb (conj Rho (conj _ (conj _ Rin))))))); lia.
  Qed.
End Go.

(** InflGzHdA10 (Section P3) and InflGzExlA9 (Section P11) *)
Section P3.
  Variable v : icvA.
  Local Abbreviation I0 := (ca_I0 v). Local Abbreviation NI := (ca_NI v).

  (** a BAD state with any message keeps LXA *)
  Lemma LXA_hbad : forall s c r m, LXA v (mkW s c r) -> -1 <= m <= 27 ->
    LXA v (mkW (iset_mode s BAD) (icset_msg c m) r).
  Proof.
    intros s c r m HX Hm. unfold LXA in *.
    cbn [w_s w_c w_r iset_mode icset_msg is_wrap is_wbits is_mode is_flags is_havedict is_back ic_msg] in *.
    destruct HX as (X1 & (X2a & X2b) & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10).
    split; [exact X1|].
    split; [split; [destruct X2a as [(W0 & _)|W]; [left; split; [exact W0 | right; reflexivity] | right; exact W] | exact X2b]|].
    split; [unfold live_modeA, BAD, SYNC; lia|].
    split; [destruct X4 as [F|[(F & _ & Fo)|[F|F]]];
            [left; exact F | right; left; split; [exact F | split; [right; reflexivity | exact Fo]]
            | right; right; left; exact F | right; right; right; exact F]|].
    split; [exact X5|]. split; [exact X6|]. split; [exact Hm|]. split; [exact X8|].
    split; [unfold bk_okA, BAD, LENEXT, DIST; split; intros E; discriminate E
           | unfold BAD, FLAGS; intros E; discriminate E].
  Qed.

  (** an input byte past the pad, whatever the registers (HNE-2 A7: InflCtx6a.cells4) *)
  Lemma lmemA_in_at : forall (w : iw) (M : word -> option byte) (i : Z), LMEMA v w M -> 0 <= i < NI ->
    cell s6a_segs M (I0 + i) 1 (arr_get (ic_input (w_c w)) i).
  Proof.
    intros w M i HM Hi. pose proof (la_in _ _ _ HM i Hi) as Cb.
    replace (I0 + 1 * i) with (I0 + i) in Cb by lia. exact Cb.
  Qed.
End P3.

(** InflGzTmA2: a NEEDBITS(K) byte loop *)
Section GLoop.
  Variable v : icvA.
  Variable RNG : footprint.
  Variables (K pcH pcX : Z) (M : word -> option byte) (P Q : iw -> bvmap 5 word -> Prop).
  Hypothesis Pb : forall w R, P w R -> ir_bits (w_r w) < K.
  Hypothesis P8 : forall w R, P w R -> ir_have (w_r w) <> 0 -> ir_bits (w_r (pull1 w)) = ir_bits (w_r w) + 8.
  Hypothesis TRIP : forall w R, P w R -> ir_have (w_r w) <> 0 ->
    exists R',
      (ir_bits (w_r (pull1 w)) < K /\ mstepsF s6a_segs RNG (mkst R (zw pcH) M s6a_rom) (mkst R' (zw pcH) M s6a_rom)
       /\ P (pull1 w) R')
      \/ (K <= ir_bits (w_r (pull1 w)) /\ mstepsF s6a_segs RNG (mkst R (zw pcH) M s6a_rom) (mkst R' (zw pcX) M s6a_rom)
          /\ Q (pull1 w) R').
  Hypothesis DRY : forall w R, P w R -> ir_have (w_r w) = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw pcH) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ LREGA_leave v w R'.

  Lemma gloop : forall (k : nat) w R, P w R -> K - ir_bits (w_r w) <= 8 * Z.of_nat k ->
    exists R' w1,
      ((NEEDBITS_k k K w = ARun tt w1
        /\ mstepsF s6a_segs RNG (mkst R (zw pcH) M s6a_rom) (mkst R' (zw pcX) M s6a_rom) /\ Q w1 R')
       \/ (NEEDBITS_k k K w = ALeave w1
           /\ mstepsF s6a_segs RNG (mkst R (zw pcH) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
           /\ LREGA_leave v w1 R'))
      /\ w_s w1 = w_s w /\ w_c w1 = w_c w /\ ir_put (w_r w1) = ir_put (w_r w) /\ ir_out (w_r w1) = ir_out (w_r w)
      /\ ir_ret (w_r w1) = ir_ret (w_r w) /\ ir_in (w_r w1) = ir_in (w_r w) /\ ir_left (w_r w1) = ir_left (w_r w).
  Proof using Pb P8 TRIP DRY.
    induction k as [|k IH]; intros w R HP Hk.
    { exfalso. pose proof (Pb w R HP). lia. }
    pose proof (Pb w R HP) as Hb.
    destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H0].
    { destruct (DRY w R HP H0) as (R' & MS & LR).
      exists R', w. split; [right; split; [exact (nb_leave k K w Hb H0) | split; [exact MS | exact LR]]|].
      repeat split; reflexivity. }
    rewrite (needbits_k_pull k K w Hb H0).
    pose proof (P8 w R HP H0) as E8.
    assert (Fr : w_s (pull1 w) = w_s w /\ w_c (pull1 w) = w_c w /\ ir_put (w_r (pull1 w)) = ir_put (w_r w)
                 /\ ir_out (w_r (pull1 w)) = ir_out (w_r w) /\ ir_ret (w_r (pull1 w)) = ir_ret (w_r w)
                 /\ ir_in (w_r (pull1 w)) = ir_in (w_r w) /\ ir_left (w_r (pull1 w)) = ir_left (w_r w))
      by (destruct w as [s c r]; cbn [pull1 w_s w_c w_r wset_r ir_put ir_out ir_ret ir_in ir_left];
          repeat split; reflexivity).
    destruct (TRIP w R HP H0) as (R1 & [(B & MS1 & HP1) | (B & MS1 & HQ1)]).
    - destruct (IH (pull1 w) R1 HP1 ltac:(lia)) as (R2 & w2 & RES & Es & Ec & Ep & Eo & Er & Ei & El).
      exists R2, w2. destruct Fr as (Fs & Fc & Fp & Fo & Fr & Fi & Fl).
      split; [| rewrite Es, Ec, Ep, Eo, Er, Ei, El; repeat split; assumption].
      destruct RES as [(HN & MS2 & HQ) | (HN & MS2 & LR)].
      + left. split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact HQ].
      + right. split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact LR].
    - exists R1, (pull1 w). split; [left | exact Fr].
      split; [exact (needbits_k_done k K (pull1 w) B)|]. split; [exact MS1 | exact HQ1].
  Qed.
End GLoop.
End FXG.
