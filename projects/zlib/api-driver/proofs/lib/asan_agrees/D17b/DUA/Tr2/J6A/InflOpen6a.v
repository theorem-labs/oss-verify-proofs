(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflOpen6a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): the facts an arm's machine lemmas take, out of ictxA / IAFP / LMEMA
   in one place (ia_open): the bounds and separations of the frame, the state block and the z_stream, their shadow
   (all zero), the frame's CONST slots, which bytes are mapped, and the footprint of each, in the forms the walks
   state them (shadow ranges as P / 2 ^ 3 + 2147450880). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Open.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation S := (ca_S v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Record OPENA (RNG : footprint) (M : word -> option byte) : Prop := OPA {
    oa_FA : 0 < FA < 2 ^ 59 /\ FA + 512 <= sp;
    oa_S : 0 < S /\ S + 7176 <= 2 ^ 47;
    oa_ZP : 0 < ZP /\ ZP + 112 <= 2 ^ 47;
    oa_DSF : S + 7176 <= FA \/ FA + 512 <= S;
    oa_DZF : ZP + 112 <= FA \/ FA + 512 <= ZP;
    oa_DZS : ZP + 112 <= S \/ S + 7176 <= ZP;
    oa_AmF : amem_rng FA 512;
    oa_AmS : amem_rng S 7176;
    oa_AmZ : amem_rng ZP 112;
    oa_ZS : shz0 s6a_segs M S 7176;
    oa_ZZ : shz0 s6a_segs M ZP 112;
    oa_fs : forall o c, In (o, c) (ia_fslots v) -> cell s6a_segs M (FA + o) 8 c;
    oa_W : forall x : word, (FA <= bv_unsigned x < FA + 512 \/ S <= bv_unsigned x < S + 7176
                             \/ ZP <= bv_unsigned x < ZP + 112) -> M x <> None;
    oa_Rf : rng RNG FA 512;
    oa_Rs : rng RNG S 7176;
    oa_Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897;
    oa_Rz : rng RNG ZP 112;
    oa_Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14 }.

  Lemma ia_open : forall (RNG : footprint) (w : iw) (M : word -> option byte),
    ictxA v -> IAFP v RNG -> LMEMA v w M -> OPENA RNG M.
  Proof.
    intros RNG w M C FP HM.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_am v C) as (_ & Am_F & _ & Am_Z & Am_S & _).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    assert (DSf : S + 7176 <= FA \/ sp <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (sp - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (ia_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (sp - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZf : ZP + 112 <= FA \/ sp <= ZP).
    { assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (sp - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (ia_d_sZ v C x Hx))) as H. lia. }
      pose proof (ptw_iv ZP 112 FA (sp - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (ia_d_ZS v C) as DZS. unfold sep in DZS.
    pose proof (la_sh _ _ _ HM) as (ZS & ZZ & _).
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    assert (Rf : rng RNG FA 512).
    { apply (rng_sub RNG FA (sp - FA)); [apply (fa_obj _ _ FP); cbn; tauto | lia | lia]. }
    assert (Rs : rng RNG S 7176) by (apply (fa_obj _ _ FP); cbn; tauto).
    assert (Rz : rng RNG ZP 112) by (apply (fa_obj _ _ FP); cbn; tauto).
    constructor.
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - clear - Am_F Fa1 Fa2 Csp1. unfold amem_rng in *. lia.
    - exact Am_S.
    - exact Am_Z.
    - exact ZS.
    - exact ZZ.
    - exact Fsl.
    - intros x [H|[H|H]]; [apply (la_map_f _ _ _ HM); lia | apply (la_map_S _ _ _ HM); lia
                          | apply (la_map_Z _ _ _ HM); lia].
    - exact Rf.
    - exact Rs.
    - pose proof (sh_rng_div RNG S 7176 (fa_sh _ _ FP S 7176 ltac:(left; cbn; tauto))) as H. unfold shlo, shln in H.
      replace ((S + 7176 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) with 897 in H; [exact H|].
      clear - CS3. Z.div_mod_to_equations. lia.
    - exact Rz.
    - pose proof (sh_rng_div RNG ZP 112 (fa_sh _ _ FP ZP 112 ltac:(left; cbn; tauto))) as H. unfold shlo, shln in H.
      replace ((ZP + 112 - 1) / 2 ^ 3 - ZP / 2 ^ 3 + 1) with 14 in H; [exact H|].
      clear - CZ3. Z.div_mod_to_equations. lia.
  Qed.
End Open.
End FXG.
