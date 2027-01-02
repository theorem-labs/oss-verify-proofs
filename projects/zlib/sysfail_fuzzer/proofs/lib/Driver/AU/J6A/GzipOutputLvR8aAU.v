(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_Lv6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflA_Lv7a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputFrameFootprintAU.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section LvR8.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation FK := (ca_FK v). Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Local Ltac insv := unfold ia_saved; cbn [In]; repeat (first [left; reflexivity | right]).
  Local Ltac regs_back Hin B1 B8 B9 B18 B19 B20 B21 B22 B23 B24 B25 B26 B27 :=
    unfold ia_saved in Hin; cbn [In] in Hin;
    repeat (destruct Hin as [Hin|Hin];
            [injection Hin as <- <-;
             first [ etransitivity; [exact B1|] | etransitivity; [exact B8|] | etransitivity; [exact B9|]
                   | etransitivity; [exact B18|] | etransitivity; [exact B19|] | etransitivity; [exact B20|]
                   | etransitivity; [exact B21|] | etransitivity; [exact B22|] | etransitivity; [exact B23|]
                   | etransitivity; [exact B24|] | etransitivity; [exact B25|] | etransitivity; [exact B26|]
                   | etransitivity; [exact B27|] ];
             unfold zw; apply Z_to_bv_bv_unsigned |]);
    contradiction.

   
  Local Ltac pre C FP HM :=
    pose proof (ia_fp_facts v _ C FP) as (Rfr & _ & _ & Rn & _ & _ & _ & _ & Rns);
    pose proof (ia_sep_facts v C) as (_ & _ & _ & DNF & _ & _ & Fa1 & _ & Fa3 & Csp & _ & _ & _ & _ & _ & _ & AmFr);
    pose proof (ia_am v C) as (_ & _ & Am_N & _);
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3);
    pose proof (la_fr _ _ _ HM) as (Fsv & _);
    pose proof (la_map_N _ _ _ HM) as MN; unfold mapped in MN.

  

  Lemma lv_T7A_real : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iregs) (R : bvmap 5 word)
                             (M : word -> option byte) (rc : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s c r) M -> FK = 0 -> sp < 2 ^ 47 ->
    (forall x : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF <= bv_unsigned x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF + 8 -> M x <> None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw NF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw rc -> 0 <= rc < 2 ^ 64 ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv6a.lv6_E) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.land (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 (Z_to_bv 5 1))) (-2))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv7a.lv_memE M NF (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw rc
      /\ (forall r o, In (r, o) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' (Z_to_bv 5 r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 (Z_to_bv 5 r))
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 2; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using.
    intros RNG s c r R M rc C FP HM HK Hsp WNs H8 H24 H27 H1 H26 Hrc.
    pre C FP HM.
    assert (U : forall w : word, 0 <= bv_unsigned w < 2 ^ 64)
      by (intros w; pose proof (bv_unsigned_in_range _ w) as K; unfold bv_modulus in K; exact K).
     
    assert (Sv : forall q o, In (q, o) ia_saved -> cell s6a_segs M (sp + (o - 672)) 8 (bv_unsigned (getr R0 (Z_to_bv 5 q)))).
    { intros q o Hin. replace (sp + (o - 672)) with (sp - IA_SAVE + o) by (unfold IA_SAVE; lia). exact (Fsv q o Hin). }
    assert (AmSv : amem_rng (sp - 672) 672) by (clear - AmFr Fa1 Fa3 Csp; unfold amem_rng in *; lia).
    rewrite HK in H1.
    destruct (ia_lv7_real M R sp NF rc
                (bv_unsigned (getr R0 (Z_to_bv 5 1))) (bv_unsigned (getr R0 (Z_to_bv 5 8)))
                (bv_unsigned (getr R0 (Z_to_bv 5 9))) (bv_unsigned (getr R0 (Z_to_bv 5 18)))
                (bv_unsigned (getr R0 (Z_to_bv 5 19))) (bv_unsigned (getr R0 (Z_to_bv 5 20)))
                (bv_unsigned (getr R0 (Z_to_bv 5 21))) (bv_unsigned (getr R0 (Z_to_bv 5 22)))
                (bv_unsigned (getr R0 (Z_to_bv 5 23))) (bv_unsigned (getr R0 (Z_to_bv 5 24)))
                (bv_unsigned (getr R0 (Z_to_bv 5 25))) (bv_unsigned (getr R0 (Z_to_bv 5 26)))
                (bv_unsigned (getr R0 (Z_to_bv 5 27))) RNG
                H8 H24 H27 H1 H26 ltac:(lia) ltac:(unfold IA_NFR in CN2; lia) Hrc
                ltac:(repeat (apply Forall_cons; [apply U|]); apply Forall_nil)
                ltac:(lia) Am_N AmSv
                (Sv 1 664 ltac:(insv)) (Sv 8 656 ltac:(insv)) (Sv 9 648 ltac:(insv)) (Sv 18 640 ltac:(insv))
                (Sv 19 632 ltac:(insv)) (Sv 20 624 ltac:(insv)) (Sv 21 616 ltac:(insv)) (Sv 22 608 ltac:(insv))
                (Sv 23 600 ltac:(insv)) (Sv 24 592 ltac:(insv)) (Sv 25 584 ltac:(insv)) (Sv 26 576 ltac:(insv))
                (Sv 27 568 ltac:(insv))
                ltac:(intros x Hx; apply MN; unfold IA_NFR; lia) WNs
                ltac:(eapply rng_sub; [exact Rfr | lia | lia]) Rn ltac:(rewrite shadow_of_div; exact Rns))
      as (R' & MS & B1 & B2 & B10 & B8 & B9 & B18 & B19 & B20 & B21 & B22 & B23 & B24 & B25 & B26 & B27 & Fr).
    exists R'. split; [exact MS|]. split; [exact B2|]. split; [exact B10|]. split; [|exact Fr].
    intros q o Hin. regs_back Hin B1 B8 B9 B18 B19 B20 B21 B22 B23 B24 B25 B26 B27.
  Qed.

  Lemma lv_T7A_fake : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iregs) (R : bvmap 5 word)
                             (M : word -> option byte) (rc flagp : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP v RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW s c r) M -> FK = NF -> sp < 2 ^ 47 ->
    (forall x : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF <= bv_unsigned x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF + 8 -> M x <> None) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (NF + 56) 8 flagp -> 0 <= flagp < 2 ^ 47 ->
    (flagp + 1 <= sp - 672 \/ sp <= flagp) -> (flagp + 1 <= NF \/ NF + 64 <= flagp) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng flagp 1 ->
    (forall x : word, bv_unsigned x = flagp -> M x <> None) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG flagp 1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw NF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw rc -> 0 <= rc < 2 ^ 64 ->
    exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv6a.lv6_E) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.land (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 (Z_to_bv 5 1))) (-2))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_Lv7a.lv_memEF M NF (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF) flagp) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw rc
      /\ (forall r o, In (r, o) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' (Z_to_bv 5 r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 (Z_to_bv 5 r))
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 2; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
  Proof using.
    intros RNG s c r R M rc flagp C FP HM HK Hsp WNs C56 Hfl DFS DFN AmL WF Rfl H8 H24 H27 H1 H26 Hrc.
    pre C FP HM.
    assert (U : forall w : word, 0 <= bv_unsigned w < 2 ^ 64)
      by (intros w; pose proof (bv_unsigned_in_range _ w) as K; unfold bv_modulus in K; exact K).
    assert (Sv : forall q o, In (q, o) ia_saved -> cell s6a_segs M (sp + (o - 672)) 8 (bv_unsigned (getr R0 (Z_to_bv 5 q)))).
    { intros q o Hin. replace (sp + (o - 672)) with (sp - IA_SAVE + o) by (unfold IA_SAVE; lia). exact (Fsv q o Hin). }
    assert (AmSv : amem_rng (sp - 672) 672) by (clear - AmFr Fa1 Fa3 Csp; unfold amem_rng in *; lia).
    rewrite HK in H1.
    destruct (ia_lv7_fake M R sp NF rc flagp
                (bv_unsigned (getr R0 (Z_to_bv 5 1))) (bv_unsigned (getr R0 (Z_to_bv 5 8)))
                (bv_unsigned (getr R0 (Z_to_bv 5 9))) (bv_unsigned (getr R0 (Z_to_bv 5 18)))
                (bv_unsigned (getr R0 (Z_to_bv 5 19))) (bv_unsigned (getr R0 (Z_to_bv 5 20)))
                (bv_unsigned (getr R0 (Z_to_bv 5 21))) (bv_unsigned (getr R0 (Z_to_bv 5 22)))
                (bv_unsigned (getr R0 (Z_to_bv 5 23))) (bv_unsigned (getr R0 (Z_to_bv 5 24)))
                (bv_unsigned (getr R0 (Z_to_bv 5 25))) (bv_unsigned (getr R0 (Z_to_bv 5 26)))
                (bv_unsigned (getr R0 (Z_to_bv 5 27))) RNG
                H8 H24 H27 H1 H26 ltac:(lia) ltac:(unfold IA_NFR in CN2; lia) Hfl Hrc
                ltac:(repeat (apply Forall_cons; [apply U|]); apply Forall_nil)
                ltac:(lia) DFS DFN Am_N AmSv AmL C56
                (Sv 1 664 ltac:(insv)) (Sv 8 656 ltac:(insv)) (Sv 9 648 ltac:(insv)) (Sv 18 640 ltac:(insv))
                (Sv 19 632 ltac:(insv)) (Sv 20 624 ltac:(insv)) (Sv 21 616 ltac:(insv)) (Sv 22 608 ltac:(insv))
                (Sv 23 600 ltac:(insv)) (Sv 24 592 ltac:(insv)) (Sv 25 584 ltac:(insv)) (Sv 26 576 ltac:(insv))
                (Sv 27 568 ltac:(insv))
                ltac:(intros x Hx; apply MN; unfold IA_NFR; lia) WNs WF
                ltac:(eapply rng_sub; [exact Rfr | lia | lia]) Rn ltac:(rewrite shadow_of_div; exact Rns) Rfl)
      as (R' & MS & B1 & B2 & B10 & B8 & B9 & B18 & B19 & B20 & B21 & B22 & B23 & B24 & B25 & B26 & B27 & Fr).
    exists R'. split; [exact MS|]. split; [exact B2|]. split; [exact B10|]. split; [|exact Fr].
    intros q o Hin. regs_back Hin B1 B8 B9 B18 B19 B20 B21 B22 B23 B24 B25 B26 B27.
  Qed.
End LvR8.
End FXG.
