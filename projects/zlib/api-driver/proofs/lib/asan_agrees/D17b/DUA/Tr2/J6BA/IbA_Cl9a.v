(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                CODELENS over the walk's relation, the
   decode, on IbA_Cl1a / Cl1b's walks. The loop's relation (cle, at the loop head tab_L +0xd64 and at the check cl_J
   +0x11c4: IbA_Tab13a.clr without have = 0), the relation once here is known (clc, at cl_C +0xeb0: a1 = the entry's
   address, s3 = here.bits), and the decode against DECODE1 (cl_dec_rel): here with or without one byte, or in() with
   nothing to give (in() is exhausted at TABLE) and inf_leave. The decode's PULL reaches in() with s4 = bits, so the
   leave end holds IbCtx6a.IBFIXL (IBFIX without s4 = S + 144;         ,        's        fit ask) and is stated as
   leave_postS, ib_arm_post's BOut as one Prop. Footprint form (          option A): runs are mstepsF over RNG. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms InfBack InflateGarbBase InflateInv InflateInvTab InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbA_Sto6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_Tab1a IbA_Tab3a IbA_Tab6a IbA_Tab8a IbA_Tab9a IbA_Tab11a IbA_Tab13a IbA_Tab16a IbA_Cl1a IbA_Cl1b IbA_ClMa.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* A08 speed kit step 6 (            ): lia over Z arithmetic only, the full lia as fallback. is_arithD / keep_arithD =
              's is_arithZ / keep_arith (                     ) plus the \/ case. *)
Local Ltac is_arithD T :=
  lazymatch T with
  | ?A /\ ?B => is_arithD A; is_arithD B
  | ?A \/ ?B => is_arithD A; is_arithD B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithD :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithD T then fail else clear H
         end.
Local Ltac lia_k := first [ (keep_arithD; lia) | lia ].
(*           A08 speed (    (2)): clear every disjunction and <> fact of the context (a clear that fails is skipped) *)
Local Ltac clear_dn := repeat match goal with H : _ \/ _ |- _ => clear H | H : ~ _ |- _ => clear H end.

(* a kept register through the keep lists (g-residue's IbA_Sto12a) *)
Ltac clA_keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  | H : forall q, getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r)
  end.
(* feed a walk's premises from the context: an assumption, lia, or an assumption up the keep lists; a footprint
   binder takes the context's footprint *)
Ltac clA_feed W :=
  repeat match type of W with
  | forall _ : footprint, _ => match goal with R_ : footprint |- _ => specialize (W R_) end
  | ?P -> _ => let H := fresh "Hfeed" in
               assert (H : P) by first [eassumption | lia | (clA_keepr; eassumption) | (clA_keepr; lia)];
               specialize (W H); clear H
  end.
(*           A08 speed (    (2)): clA_feed's own closers, reordered: the register premises (getr R' r = ..)
   are closed by clA_keepr; eassumption, so it goes before lia (lia failed on them, about 4 s each, over the whole
   context); lia over the context without its disjunctions and <> facts before the whole-context lia. clA_feed
   itself is unchanged *)
Local Ltac clA_feedD W :=
  repeat match type of W with
  | forall _ : footprint, _ => match goal with R_ : footprint |- _ => specialize (W R_) end
  | ?P -> _ => let H := fresh "Hfeed" in
               assert (H : P) by first [eassumption | (clA_keepr; eassumption) | (clear_dn; lia) | lia
                                       | (clA_keepr; clear_dn; lia) | (clA_keepr; lia)];
               specialize (W H); clear H
  end.
(* a store ib_mframe lets change, by its disjunct (g-residue's IbA_Sto12a) *)
Ltac clA_pick k :=
  lazymatch k with
  | 0 => left | 1 => right; left | 2 => right; right; left | 3 => do 3 right; left | 4 => do 4 right; left
  | 5 => do 5 right; left | 6 => do 6 right; left | 7 => do 7 right
  end.
Ltac clA_mfr k :=
  apply IbA_Sto6a.ib_mframe_w; rewrite ?length_Z_to_le_bytes; [lia | lia | intros ? ?; clA_pick k; try unfold IB_CSTK; lia].

(* the context's layout facts for the CODELENS relational proofs *)
Ltac clA_ctx v C HM :=
  pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4); pose proof (bx_S v C) as (CS1 & CS2 & CS3);
  pose proof (bx_NF v C) as (CN1 & CN2 & CN3); pose proof (bx_CP v C) as (CC1 & CC2 & CC3);
  pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3);
  pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _);
  pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2);
  pose proof (bx_d_ZS v C) as DZS; pose proof (bx_d_fN v C) as DfN; pose proof (bx_d_SC v C) as DSC;
  unfold IB_SAVE, IB_NFR in *;
  assert (S47 : bc_S v + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia);
  assert (Z47 : bc_ZP v + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia);
  assert (N47 : bc_NF v + 64 <= 2 ^ 47) by (clear - Am_N; unfold amem_rng, SHB, HIGHMEM_LO in Am_N; lia);
  assert (DS : bc_S v + 7176 <= fa_of (bc_sp v) \/ fa_of (bc_sp v) + 472 <= bc_S v);
  [ assert (P_ : forall x, bc_S v <= x < bc_S v + 7176 -> ~ (fa_of (bc_sp v) <= x < fa_of (bc_sp v) + (bc_sp v - fa_of (bc_sp v))));
    [ intros x Hx; pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H_; lia
    | pose proof (ptw_iv (bc_S v) 7176 (fa_of (bc_sp v)) (bc_sp v - fa_of (bc_sp v)) ltac:(lia) ltac:(lia) P_); lia ]
  | ];
  assert (DZF : bc_ZP v + 112 <= fa_of (bc_sp v) \/ fa_of (bc_sp v) + (bc_sp v - fa_of (bc_sp v)) <= bc_ZP v);
  [ assert (P_ : forall x, bc_ZP v <= x < bc_ZP v + 112 -> ~ (fa_of (bc_sp v) <= x < fa_of (bc_sp v) + (bc_sp v - fa_of (bc_sp v))));
    [ intros x Hx; pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H_; lia
    | exact (ptw_iv (bc_ZP v) 112 (fa_of (bc_sp v)) (bc_sp v - fa_of (bc_sp v)) ltac:(lia) ltac:(lia) P_) ]
  | ];
  assert (DSN : bc_S v + 7176 <= bc_NF v \/ bc_NF v + 64 <= bc_S v);
  [ assert (P_ : forall x, bc_S v <= x < bc_S v + 7176 -> ~ (bc_NF v <= x < bc_NF v + 64));
    [ intros x Hx; pose proof (proj2 (proj2 (bx_d_sS v C x Hx))) as H_; unfold IB_NFR in H_; lia
    | pose proof (ptw_iv (bc_S v) 7176 (bc_NF v) 64 ltac:(lia) ltac:(lia) P_); lia ]
  | ];
  pose proof (bm_fr _ _ _ _ HM) as Hfr;
  pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit step 6: D6A/ShadowSym.v's sh_rd / sh_sep word for word, `lia` -> `lia_k` (text-local). *)
Local Ltac sh_rd ::=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ => apply (sh0_rd segs m P len x H); lia_k
              end
            | match goal with
              | H : StackA.stk_shz0 segs m ?sp ?STK |- _ => apply (stk0_rd segs m sp STK x H); lia_k
              end ]
  end.
Local Ltac sh_sep ::=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); lia_k
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); lia_k
              end ]
  end.

Section ClRel.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> ib_mframe v M M' -> HP M'.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation CP := (bc_CP v).
  Local Abbreviation NF := (bc_NF v).
  Local Abbreviation CSP := (bc_CSP v).
  Local Abbreviation sp := (bc_sp v).

  (** ib_arm_post's BOut, as one Prop (since          its register part is IbCtx6a.IBFIXL, IBFIX without
      s4 = S + 144:        's        ask). zlib 1.4, "IBFIX set" (            's              ): IBFIX again, since
      inf_leave stores strm->next_in through s6 *)
  Definition leave_postS (b' : ibst) (M : word -> option byte) (R' : bvmap 5 word) (M' : word -> option byte) : Prop :=
    ib_mframe v M M' /\ (exists I0' p', IBMEM v (bput b' p') I0' M') /\ IBFIX v R' /\ IBVARSL v (b_w b') R'
    /\ cell s6a_segs M' (FA + 392) 8 (ir_left (w_r (b_w b')))
    /\ getr R' 19 = zw (ir_ret (w_r (b_w b')))
    /\ getr R' 24 = zw (if ir_ret (w_r (b_w b')) =? Z_STREAM_END then Z_BUF_ERROR else ir_ret (w_r (b_w b'))).

  Lemma leave_postS_of : forall (A : Type) (b' : ibst) M R' M',
    ib_arm_post v (BOut A b') M R' M' pcb_leave -> leave_postS b' M R' M'.
  Proof.
    intros A b' M R' M' (MF & _ & HM & HF & HV & CL & G22 & G19). unfold leave_postS.
    split; [exact MF|]. split; [exact HM|]. split; [exact HF|]. auto.
  Qed.

  Lemma leave_postS_to : forall (A : Type) (b' : ibst) M R' M',
    leave_postS b' M R' M' -> ib_arm_post v (BOut A b') M R' M' pcb_leave.
  Proof.
    intros A b' M R' M' (MF & HM & HF & HV & CL & G22 & G19). unfold ib_arm_post.
    split; [exact MF|]. split; [reflexivity|]. split; [exact HM|]. split; [exact HF|]. auto.
  Qed.

  (** IbIn6a.ib_in_null_at, its end as leave_postS *)
  Lemma ib_in_null_atS : forall (ra : Z) (bx : ibst) (w : iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    ret_ok (zw ra) ->
    (forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
       exists R0', mstepsF s6a_segs RNG (mkst R0 (zw ra) M0 s6a_rom) (mkst R0' (zw pcb_innull) M0 s6a_rom)
                   /\ (forall q, reg_in q [21]%bv = false -> getr R0' q = getr R0 q)) ->
    IBMEM v (bset_w bx w) I M -> IBFIX v R -> ir_have (w_r w) = 0 ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r w)) ->
    getr R 10 = zw CP -> getr R 11 = zw (NF + 32) -> getr R 1 = zw ra ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw AddrA.f_ib_in) M s6a_rom) (mkst R' (zw pcb_leave) M' s6a_rom)
      /\ leave_postS (mkB (set_ret (null_in w) Z_BUF_ERROR) (b_i bx) (b_o bx)) M R' M'.
  Proof.
    fp_ctx v C RNG FP.
    intros ra bx w I R M RET RF HM HF Hh0 CL G10 G11 G1 Hn Hz.
    destruct (ib_in_null_at v C RNG FP ra bx w I R M RET RF HM HF Hh0 CL G10 G11 G1 Hn Hz)
      as (R' & M' & MS & MF & HM' & HF' & HV' & C400' & R'22 & R'19).
    exists R', M'. split; [exact MS|]. unfold leave_postS.
    split; [exact MF|].
    split; [exists 0, (ir_put (w_r (b_w (mkB (set_ret (null_in w) Z_BUF_ERROR) (b_i bx) (b_o bx))))); rewrite bput_id;
            exact HM'|].
    split; [exact HF'|]. split; [exact HV'|]. split; [exact C400'|]. split; [exact R'22 | exact R'19].
  Qed.

  (** zlib 1.4 (                       ): IbIn6a.ib_in_null_at through CODELENS' own refusal stub
      (IbA_Cl1b.pcb_innull3 = +0x2734, which also does `mv s6,s10`), its end as leave_postS; s10 = ZP at the call *)
  Lemma ib_in_null_atS3 : forall (ra : Z) (bx : ibst) (w : iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    ret_ok (zw ra) ->
    (forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
       exists R0', mstepsF s6a_segs RNG (mkst R0 (zw ra) M0 s6a_rom) (mkst R0' (zw pcb_innull3) M0 s6a_rom)
                   /\ (forall q, reg_in q [21]%bv = false -> getr R0' q = getr R0 q)) ->
    IBMEM v (bset_w bx w) I M -> IBFIXL v R -> getr R 26 = zw (bc_ZP v) -> ir_have (w_r w) = 0 ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r w)) ->
    getr R 10 = zw CP -> getr R 11 = zw (NF + 32) -> getr R 1 = zw ra ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw AddrA.f_ib_in) M s6a_rom) (mkst R' (zw pcb_leave) M' s6a_rom)
      /\ leave_postS (mkB (set_ret (null_in w) Z_BUF_ERROR) (b_i bx) (b_o bx)) M R' M'.
  Proof.
    fp_ctx v C RNG FP.
    intros ra bx w I R M RET RF HM HF H26 Hh0 CL G10 G11 G1 Hn Hz.
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & _).
    assert (Z47 : bc_ZP v + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4).
    destruct (in_null_call v C RNG FP ra bx w I R M RET HM F2 G10 G11 G1 Hn Hz) as (R2 & MS2 & R2_10 & FR2).
    set (M1 := wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw ra)))) in *.
    destruct (RF M1 R2 R2_10) as (R3 & MS3 & FR3).
    unfold IB_CSTK, IB_NFR in *.
    destruct (cl_in_fail_run RNG M1 R3 (NF + 32) (bc_ZP v) ltac:(rewrite FR3, FR2 by reflexivity; exact F23)
                ltac:(rewrite FR3, FR2 by reflexivity; exact H26) ltac:(lia) ltac:(lia)
                ltac:(intros x Hx; apply wbytes_grows, (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia)
                (fp_nfslot v RNG FP))
      as (R4 & MS4 & R4_21 & R4_24 & R4_19 & R4_22 & FR4).
    set (M' := wbytes M1 (zw (NF + 32)) (Z_to_le_bytes 8 0)).
    exists R4, M'.
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
    unfold leave_postS.
    split.
    { split; [intros x Hx; apply wbytes_grows, wbytes_grows, Hx|].
      intros x X1 X2 X3 X4 X5 X6 X7 X8. subst M' M1.
      rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try reflexivity; unfold IB_CSTK in *; lia. }
    split.
    { exists 0, (ir_put (w_r (b_w (mkB (set_ret (null_in w) Z_BUF_ERROR) (b_i bx) (b_o bx))))). rewrite bput_id.
      subst M'. pose proof (ibmem_cslot v _ I M (CSP - 8) (Z_to_le_bytes 8 (bv_unsigned (zw ra))) C HM
                              ltac:(unfold IB_CSTK; lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)) as HM1.
      exact (ibmem_null v (bset_w bx w) I M1 Z_BUF_ERROR C HM1). }
    split.
    { (* "IBFIX set": the stub's `mv s6,s10` gives s6 = ZP (cl_in_fail_run's R4_22) *)
      unfold IBFIX. rewrite !FR4, !FR3, !FR2 by reflexivity. repeat split; assumption. }
    split.
    { unfold IBVARSL. cbn [b_w set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have]. exact R4_21. }
    split.
    { subst M' M1. cbn [b_w set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_left].
      pose proof (bx_d_fC v C). pose proof (bx_d_fN v C). unfold IB_CSTK, IB_NFR, IB_SAVE in *.
      apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
    cbn [b_w set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_ret]. unfold Z_BUF_ERROR, Z_STREAM_END.
    split; [exact R4_19 | exact R4_24].
  Qed.

  (** the loop's relation, at its head (tab_L) and at its check (cl_J). zlib 1.4 (                       ): IBVARS3,
      s4 = nlen's shadow address, s10 = ZP (1.3.1: s8 = S + 148, s10 = CP) *)
  Definition cle (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let w := b_w bx in let s := w_s w in
    IBMEM v bx I0 M /\ HP M /\ IBFIX v R /\ IBVARS3 w R /\ tkeep v w R M /\ tfr2 v M /\ tcells v s M
    /\ getr R 20 = zw ((S + 148) / 2 ^ 3 + 2147450880) /\ getr R 26 = zw (bc_ZP v)
    /\ cell s6a_segs M (S + 120) 8 (S + 1384) /\ cell s6a_segs M (S + 136) 4 (is_lenbits s)
    /\ cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * is_next s) /\ 2 <= is_next s <= it_room CODES
    /\ bk_clinv s /\ is_mode s = TABLE /\ snd (ZArmsGen.ib_in (b_i bx)) = [] /\ zlength (snd (b_i bx)) < 2 ^ 31.

  (** here known (cl_C): a1 = the entry's address, s3 = here.bits *)
  Definition clc (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z) : Prop :=
    let w := b_w bx in let s := w_s w in
    IBMEM v bx I0 M /\ HP M /\ IBFIX v R /\ IBVARS3 w R /\ tkeep v w R M /\ tfr2 v M /\ tcells v s M
    /\ getr R 20 = zw ((S + 148) / 2 ^ 3 + 2147450880) /\ getr R 26 = zw (bc_ZP v)
    /\ cell s6a_segs M (S + 120) 8 (S + 1384) /\ cell s6a_segs M (S + 136) 4 (is_lenbits s)
    /\ cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * is_next s) /\ 2 <= is_next s <= it_room CODES
    /\ bk_clinv s /\ is_mode s = TABLE /\ snd (ZArmsGen.ib_in (b_i bx)) = [] /\ zlength (snd (b_i bx)) < 2 ^ 31
    /\ is_have s < is_nlen s + is_ndist s
    /\ (exists i, getr R 11 = zw (S + 1384 + 4 * i) /\ 0 <= i < 1444 /\ here = arr_get (is_codes s) i)
    /\ getr R 24 = zw (code_bits here) /\ 0 <= here < 2 ^ 32 /\ 1 <= code_bits here <= 7
    /\ code_bits here <= ir_bits (w_r w).

  (** the code-length code's entries: at most 7 bits, at least 1 (J6BP/IbA_Cl9p) *)
  Lemma cl_entry_bits : forall (s : inflate_state) (h : Z), bk_clinv s -> 0 <= h ->
    1 <= code_bits (code_at s (is_lencode s) (BITSv h (is_lenbits s))) <= is_lenbits s
    /\ is_lencode s = CDyn 0 /\ 1 <= is_lenbits s <= 7
    /\ code_at s (is_lencode s) (BITSv h (is_lenbits s)) = arr_get (is_codes s) (BITSv h (is_lenbits s))
    /\ 0 <= BITSv h (is_lenbits s) < 2 ^ is_lenbits s.
  Proof.
    intros s h I Hh. destruct I as (_ & _ & _ & Cok & _ & Hlb & _).
    unfold ctab_ok in Cok. destruct (ctab_ok_cases _ _ _ _ Cok) as (Elc & _ & T).
    pose proof (BITSv_bound h (is_lenbits s) ltac:(lia)) as Bi.
    destruct (tab_root_entry _ _ _ _ _ T Bi) as (Hcb & _).
    rewrite Elc. split; [exact Hcb|]. split; [reflexivity|]. split; [exact Hlb|]. split; [reflexivity | exact Bi].
  Qed.

  (** the decode over the relation: here (a byte from next at most), or in() refusing and inf_leave *)
  Lemma cl_dec_rel : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    cle bx I0 R M -> is_have (w_s (b_w bx)) < is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) ->
    match DECODE1 (is_lencode (w_s (b_w bx))) (is_lenbits (w_s (b_w bx))) (b_w bx) with
    | ARun here wd => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_L) M s6a_rom) (mkst R1 (zw cl_C) M1 s6a_rom)
        /\ ib_mframe v M M1 /\ clc (bset_w bx wd) I0 R1 M1 here
    | ALeave wl => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_L) M s6a_rom) (mkst R1 (zw pcb_leave) M1 s6a_rom)
        /\ leave_postS (mkB (set_ret (null_in wl) Z_BUF_ERROR) (b_i bx) (b_o bx)) M R1 M1
    | ARet _ _ => False
    end.
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M HE Hlt.
    destruct HE as (HM & HPM & HF & HV & TK & T2 & TC & G20 & G26 & C104 & C120 & C144 & Hnx & HI & Hm & Hn & Hz).
    clA_ctx v C HM.
    pose proof (bm_arrs _ _ _ _ HM) as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & _).
    assert (C424 : cell s6a_segs M (FA + 424) 8 (S + 120)) by tb_fs.
    assert (C408 : cell s6a_segs M (FA + 408) 8 (S + 136)) by tb_fs.
    assert (C432 : cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in) by tb_fs.
    assert (C432' : cell s6a_segs M (FA + 432) 8 CP) by tb_fs.
    assert (HZP : 0 <= bc_ZP v < 2 ^ 47) by lia.
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20). pose proof HV as (V26 & V18 & V21).
    pose proof TK as (T22 & CL & TF & Hlf & CPt & Hb & Hh & Hin).
    pose proof T2 as (T8 & T344 & T336).
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    assert (HFN : 472 <= bc_sp v - FA) by lia.
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I0 M) by (rewrite bset_w_self; exact HM).
    set (w := b_w bx) in *. set (s := w_s w) in *.
    set (hold := ir_hold (w_r w)) in *. set (bits := ir_bits (w_r w)) in *.
    destruct (cl_entry_bits s hold HI ltac:(lia)) as (Hcb & Elc & Hlb & Ecat & Bi).
    set (lb := is_lenbits s) in *.
    assert (H64 : 0 <= hold < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hh|]. apply Z.pow_le_mono_r; lia. }
    assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia).
    pose proof (B3 (BITSv hold lb) ltac:(lia)) as Rc.
    unfold DECODE1. change 8%nat with (Datatypes.S 7).
    destruct (Z_le_gt_dec (code_bits (code_at s (is_lencode s) (BITSv hold lb))) bits) as [Hhit|Hmiss].
    - (* here at once *)
      rewrite (dec_hit 7 (is_lencode s) lb w Hhit). fold s hold. rewrite Ecat in Hhit, Hcb |- *.
      pose proof (cl_dec_hit M R FA S hold bits lb (arr_get (is_codes s))) as W. clA_feed W.
      destruct W as (R1 & MS & R1_11 & R1_19 & FR1).
      exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|].
      unfold clc. rewrite b_w_bset. fold w s.
      split; [exact HMw|]. split; [exact HPM|]. split; [unfold IBFIX; clA_keepr; exact HF|].
      split; [unfold IBVARS3; clA_keepr; exact HV|].
      split; [unfold tkeep; cbv zeta; clA_keepr; exact TK|]. split; [exact T2|]. split; [exact TC|].
      split; [clA_keepr; exact G20|]. split; [clA_keepr; exact G26|].
      split; [exact C104|]. split; [exact C120|]. split; [exact C144|].
      split; [exact Hnx|]. split; [exact HI|]. split; [exact Hm|]. split; [exact Hn|]. split; [exact Hz|].
      split; [exact Hlt|].
      split; [exists (BITSv hold lb); split; [rewrite R1_11; f_equal; lia | split; [lia | reflexivity]]|].
      split; [exact R1_19|]. split; [exact Rc|]. split; [lia | exact Hhit].
    - pose proof Hcb as Hcb0. rewrite Ecat in Hmiss, Hcb0.
      destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
      + (* nothing unread: in() refuses *)
        rewrite (dec_leave 7 (is_lencode s) lb w ltac:(fold s hold bits; rewrite Ecat; lia) H0).
        pose proof (cl_dec_short M R FA S hold bits lb (arr_get (is_codes s))) as W. clA_feed W.
        destruct W as (R1 & MS1 & R1_20 & R1_19 & FR1).
        rewrite H0 in V21.
        pose proof (cl_pull_call RNG M R1 FA NF CP) as W2. clA_feed W2.
        destruct W2 as (R2 & MS2 & R2_10 & R2_11 & R2_1 & FR2).
        assert (RET : ret_ok (zw cl_R)) by (unfold cl_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
        destruct (ib_in_null_atS3 cl_R bx w I0 R2 M RET
                    ltac:(intros M0 R0 H; destruct (cl_ret_fail RNG M0 R0 H) as (R0' & MS0 & _ & F0);
                          exists R0'; split; [exact MS0 | exact F0])
                    HMw ltac:(unfold IBFIXL; clA_keepr; repeat split; assumption) ltac:(clA_keepr; exact G26)
                    H0 CL R2_10 R2_11 R2_1 Hn Hz)
          as (R' & M' & MS' & POST).
        exists R', M'. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS'))|].
        exact POST.
      + (* one byte off next, then here *)
        destruct (tab_in_rng v C RNG FP bx I0 M HM H1) as (P & L & FpP & FpPs & HP0 & HL & HPL & Hx & Hxe & HL31 & AmP & DPN & Zp).
        pose proof (bm_inrng _ _ _ _ HM) as (Hv0 & _).
        pose proof (bm_in _ _ _ _ HM) as Min.
        fold w in Hx, Hxe, Hv0, Min.
        assert (Hh31 : ir_have (w_r w) < 2 ^ 31) by lia.
        pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby.
        rewrite Z.mul_0_r, !Z.add_0_r in Cby.
        pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
        set (x := I0 + ir_next (w_r w)) in *.
        set (byte := arr_get (ic_input (w_c w)) (ir_next (w_r w))) in *.
        pose proof (bm_next _ _ _ _ HM) as Cnx. fold w x in Cnx.
        assert (WN : forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None)
          by (intros y Hy; apply (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia).
        assert (Hb6 : 0 <= bits <= 6) by lia.
        destruct (pull1_vals w ltac:(lia) Hh Hby ltac:(lia)) as (Ph & Pb & Pv & Ph2).
        fold hold bits byte in Ph, Pb.
        (*           A08 speed (    (2)): the nia over its own facts first, the whole context after *)
        destruct (cl_entry_bits s (hold + byte * 2 ^ bits) HI ltac:(first [ (clear - Hh Hby; nia) | nia ]))
          as (Hcb' & _ & _ & Ecat' & Bi').
        fold lb in Ecat', Hcb', Bi'. rewrite Ecat' in Hcb'.
        rewrite (dec_pull 6 (is_lencode s) lb w ltac:(fold s hold bits; rewrite Ecat; lia) H1
                   ltac:(change (w_s w) with s; rewrite Ph, Pb, Ecat'; fold lb; lia)).
        rewrite Ph. change (w_s w) with s. rewrite Ecat'.
        pose proof (B3 (BITSv (hold + byte * 2 ^ bits) lb) ltac:(lia)) as Rc'.
        pose proof (cl_dec_short M R FA S hold bits lb (arr_get (is_codes s))) as W. clA_feed W.
        destruct W as (R1 & MS1 & R1_20 & R1_19 & FR1).
        assert (DNS : NF + 64 <= S \/ S + 7176 <= NF) by lia.
        assert (DNF : NF + 64 <= FA \/ FA + (bc_sp v - FA) <= NF) by lia.
        assert (Hcb2 : code_bits (arr_get (is_codes s) (BITSv (byte * 2 ^ bits + hold) lb)) <= bits + 8)
          by (replace (byte * 2 ^ bits + hold) with (hold + byte * 2 ^ bits) by lia; lia).
        pose proof (cl_pull_done M R1 FA S lb (bc_sp v - FA) (arr_get (is_codes s))) as W2. clA_feed W2.
        specialize (W2 NF x byte P L). clA_feed W2.
        specialize (W2 hold bits (ir_have (w_r w)) (bc_ZP v)). clA_feedD W2.
        destruct W2 as (R2 & MS2 & R2_26 & R2_18 & R2_20 & R2_21 & R2_19 & R2_11 & FR2).
        replace (byte * 2 ^ bits + hold) with (hold + byte * 2 ^ bits) in * by lia.
        pose proof (ibmem_pull1 v C bx I0 M HM ltac:(fold w; lia)) as HM1. fold w x in HM1.
        set (M1 := wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) in *.
        assert (MF1 : ib_mframe v M M1) by (subst M1; clA_mfr 1).
        assert (Wo : forall a n y, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> (a + Z.of_nat n <= NF + 32 \/ NF + 40 <= a) ->
                       cell s6a_segs M a n y -> cell s6a_segs M1 a n y).
        { intros a n y Ha0 Ha1 Ha Cy. subst M1. apply cell_write_other; [exact Cy | ..]; rewrite ?length_Z_to_le_bytes; lia. }
        exists R2, M1. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|]. split; [exact MF1|].
        unfold clc. rewrite b_w_bset. change (w_s (pull1 w)) with s.
        split; [exact HM1|]. split; [exact (HP_mf M M1 HPM MF1)|].
        split; [unfold IBFIX; rewrite R2_20; clA_keepr; repeat split; assumption|].
        split; [unfold IBVARS3; rewrite Ph, Pb, Pv; split; [exact R2_26|]; split; [exact R2_18 | exact R2_21]|].
        split.
        { unfold tkeep. cbv zeta. change (ir_left (w_r (pull1 w))) with (ir_left (w_r w)).
          change (ir_put (w_r (pull1 w))) with (ir_put (w_r w)).
          split; [clA_keepr; exact T22|].
          split; [apply Wo; [lia | cbn; lia | cbn; lia | exact CL]|].
          split; [subst M1; apply tfr_w; [exact C | exact TF | tb_len ..]|]. split; [exact Hlf|].
          split; [apply Wo; [lia | cbn; lia | cbn; lia | exact CPt]|].
          split; [rewrite Pb; lia|]. split; [exact Ph2|].
          intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
          replace (ir_next (w_r w) + 1 + j) with (ir_next (w_r w) + (1 + j)) by lia. apply Hin. lia. }
        split.
        { destruct T2 as (A8 & A344 & A336). unfold tfr2.
          split; [apply Wo; [lia | cbn; lia | cbn; lia | exact A8]|].
          split; [apply Wo; [lia | cbn; lia | cbn; lia | exact A344] | apply Wo; [lia | cbn; lia | cbn; lia | exact A336]]. }
        split.
        { destruct TC as (A128 & A132 & A136 & A140). unfold tcells.
          split; [apply Wo; [lia | cbn; lia | cbn; lia | exact A128]|].
          split; [apply Wo; [lia | cbn; lia | cbn; lia | exact A132]|].
          split; [apply Wo; [lia | cbn; lia | cbn; lia | exact A136] | apply Wo; [lia | cbn; lia | cbn; lia | exact A140]]. }
        split; [clA_keepr; exact G20|]. split; [clA_keepr; exact G26|].
        split; [apply Wo; [lia | cbn; lia | cbn; lia | exact C104]|].
        split; [apply Wo; [lia | cbn; lia | cbn; lia | exact C120]|].
        split; [apply Wo; [lia | cbn; lia | cbn; lia | exact C144]|].
        split; [exact Hnx|]. split; [exact HI|]. split; [exact Hm|]. split; [exact Hn|]. split; [exact Hz|].
        split; [exact Hlt|].
        split; [exists (BITSv (hold + byte * 2 ^ bits) lb); split; [rewrite R2_11; f_equal; lia | split; [lia | reflexivity]]|].
        split; [exact R2_19|]. split; [exact Rc'|]. split; [lia | rewrite Pb; lia].
  Qed.
End ClRel.
End FXG.
