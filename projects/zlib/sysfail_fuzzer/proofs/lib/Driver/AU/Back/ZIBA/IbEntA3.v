(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.ZIBA Require Import IbEntA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.ZIBA Require Import IbEntA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.ZIBA Require Import IbEntA2b.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Lemma disj_cons : forall a n F b m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges [(a, n)] b m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges F b m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges ((a, n) :: F) b m.
Proof.
  intros a n F b m D1 D2 x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|Hin].
  - apply (D1 x Hx). cbn [in_franges]. left. exact Hin.
  - exact (D2 x Hx Hin).
Qed.
Lemma disj_nil : forall b m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges [] b m.
Proof. intros b m x _ Hin. exact Hin. Qed.
Lemma disj_off : forall B o1 m o2 n, (o1 + m <=? o2) || (o2 + n <=? o1) = true ->
  disj_franges [(B + o2, n)] (B + o1) m.
Proof.
  intros B o1 m o2 n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
  apply Bool.orb_true_iff in H. destruct H as [H|H]; apply Z.leb_le in H; lia.
Qed.
Lemma disj_sep : forall X LX Y LY o1 m o2 n, (X + LX <= Y \/ Y + LY <= X) ->
  (0 <=? o1) && (o1 + m <=? LX) && (0 <=? o2) && (o2 + n <=? LY) = true ->
  disj_franges [(Y + o2, n)] (X + o1) m.
Proof.
  intros X LX Y LY o1 m o2 n D H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
  repeat rewrite Bool.andb_true_iff in H. destruct H as (((H1 & H2) & H3) & H4).
  apply Z.leb_le in H1, H2, H3, H4. lia.
Qed.
Lemma or_swap : forall A B : Prop, A \/ B -> B \/ A.
Proof. intros A B [H|H]; [right|left]; exact H. Qed.
Lemma sh_sh_apart : forall N P len, N mod 32 = 0 -> P mod 8 = 0 -> 0 <= P -> 0 < len -> 0 <= N ->
  (P + len <= N \/ N + 64 <= P) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges [(N / 2 ^ 3 + 2147450880, 8)] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len)).
Proof.
  intros N P len HN HP HP0 Hl HN0 D y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
  unfold nshz, shadow_of, SHB in *. rewrite !Z.shiftr_div_pow2 in Hy by lia.
  rewrite Z2Nat.id in Hy by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.
Definition hid (P : Prop) : Prop := P.
Ltac hide_disj := repeat match goal with H : ?A \/ ?B |- _ => change (hid (A \/ B)) in H end.
Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Ltac keep_ar :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then revert H else clear H
         end;
  intros.
Ltac lia_ka := first [ solve [ keep_ar; lia ] | lia ].
Ltac disj1_lia :=
  let y := fresh "y" in let Hy := fresh "Hy" in let Hin := fresh "Hin" in
  intros y Hy Hin; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in Hin; destruct Hin as [Hin|[]];
  first [ solve [ clear - Hy Hin; lia ]
        | match goal with D : hid _ |- _ => unfold hid in D; solve [ clear - Hy Hin D; lia ] end
        | lia_ka
        | match goal with D : hid _ |- _ => unfold hid in D; revert D; keep_ar; lia end
        | lia | match goal with D : hid _ |- _ => unfold hid in D; lia end ].
Ltac disj1_sep :=
  match goal with
  | D : hid (?X + ?LX <= ?Y \/ ?Y + ?LY <= ?X) |- disj_franges [(?Y + ?o2, ?n)] (?X + ?o1) ?m =>
      apply (disj_sep X LX Y LY o1 m o2 n); [exact D | reflexivity]
  | D : hid (?Y + ?LY <= ?X \/ ?X + ?LX <= ?Y) |- disj_franges [(?Y + ?o2, ?n)] (?X + ?o1) ?m =>
      apply (disj_sep X LX Y LY o1 m o2 n); [exact (or_swap _ _ D) | reflexivity]
  end.
Ltac disj1 := first [ solve [ apply disj_off; reflexivity ] | solve [ disj1_sep ] | disj1_lia ].
Ltac disjL := repeat first [ apply disj_nil | (apply disj_cons; [disj1 |]) ].
Ltac tr_cells Mo Mn AG :=
  repeat match goal with
  | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mo ?a ?w ?v |- _ =>
      let H' := fresh "T" in
      assert (H' : cell s6a_segs Mn a w v)
        by (eapply cell_agree_out; [exact AG | disjL | lia_ka | lia_ka | exact H]);
      clear H
  end.
Ltac tr_cell1 Mo Mn AG :=
  match goal with
  | H : cell s6a_segs Mo ?a ?w ?v |- _ =>
      let H' := fresh "T" in
      assert (H' : cell s6a_segs Mn a w v)
        by (eapply cell_agree_out; [exact AG | disjL | lia_ka | lia_ka | exact H]);
      clear H
  end.
Ltac wr := intros ?x ?Hx;
  match goal with H : forall y : word, _ -> ?Mk y <> None |- ?Mk _ <> None => apply H; lia end.
Ltac sh_tr AG H DX AmX :=
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowE1.shz0_agree; [exact AG | | exact H];
  repeat first [ apply disj_nil
               | (apply disj_cons; [first [ apply DX; apply AmX; lia
                                          | apply sh_sh_apart; [lia | lia | lia | lia | lia | assumption] ] |]) ].
Ltac tr_mapped Mo Mn G :=
  repeat match goal with
  | H : forall x : word, ?lo <= bv_unsigned x < ?hi -> Mo x <> None |- _ =>
      let H' := fresh "W" in
      assert (H' : forall x : word, lo <= bv_unsigned x < hi -> Mn x <> None) by (intros x Hx; apply G, H, Hx);
      clear H
  end.
Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R q |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R' ?r] => rewrite (H r) by reflexivity
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Ent.
  Variable v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbFp6a.IBFP v RNG.
  Hypothesis CSPe : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_CSP v = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_sp v).
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_sp v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_sp v)). Local Abbreviation S := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_S v).
  Local Abbreviation ZP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_ZP v). Local Abbreviation CP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_CP v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_NF v).
  Lemma ib_entry_b : forall (Mm : word -> option byte) (R : bvmap 5 word) (NIN NN W ws : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw NF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ZP ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB ->
    0 <= NIN < 2 ^ 63 -> 0 <= NN < 2 ^ 31 -> 0 < ws < 2 ^ 31 -> 0 <= W < 2 ^ 63 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mm ZP 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mm S 7176 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mm (ZP + 56) 8 S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mm ZP 8 NIN -> (NIN <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mm (ZP + 8) 4 NN) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mm (S + 88) 8 W -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mm (S + 72) 4 ws ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mm (FA + 352) 8 CP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mm (FA + 360) 8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_ib_out ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mm (FA + 448) 8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_ib_in -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs Mm (FA + 456) 8 CP ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped Mm FA (sp - FA) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped Mm NF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IB_NFR -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped Mm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF) 8 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped Mm ZP 112 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped Mm S 7176 ->
    exists R' M', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.ZIBA.IbEntA1.pcb_ret0) Mm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_disp) M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (if NIN =? 0 then 0 else NN)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 3 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 3 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 4 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 4
      /\ (forall o c, In (o, c) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_fslots v) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (FA + o) 8 c)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (FA + 376) 8 ws /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (FA + 328) 8 W
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NF + 32)) 1 0
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (NF + 32) 8 NIN
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 8) 4 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.TYPE /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 12) 4 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 76) 4 0
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (ZP + 48) 8 0
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(FA, 504); (NF, 40); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF, 8); (ZP + 48, 8); (S + 8, 8); (S + 76, 4)] Mm M'
      /\ (forall x : word, Mm x <> None -> M' x <> None).
  Proof using fx v C RNG FP.
  clear CSPe.
    intros Mm R NIN NN W ws H2 H8 H9 H10 H18 H23 Hnin Hnn Hws HW Z0 S0 CS CN CNN CW Cws C352 C360 C448 C456
      MF MN MSN MZ MS.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_d_fN v C) as DfN0. pose proof (bx_d_ZS v C) as DZS.
    pose proof (bx_am v C) as (Am_C & Am_F0 & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds sp) as (Fa1 & Fa2).
    assert (Ei : (addr! (AddrAUS.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrAUS.img_hi) by (vm_compute; reflexivity).
    assert (Ei2 : AddrAUS.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
    unfold IB_SAVE, IB_NFR in *.
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (F47 : sp <= 2 ^ 47) by lia.
    assert (Am_F : amem_rng FA 504) by (clear - Am_F0 Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DfZ : ZP + 112 <= FA \/ FA + 504 <= ZP).
    { pose proof (iv_apart ZP 112 FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))); lia))). lia. }
    assert (DfS : S + 7176 <= FA \/ FA + 504 <= S).
    { pose proof (iv_apart S 7176 FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sS v C x Hx))); lia))). lia. }
    assert (DNZ : ZP + 112 <= NF \/ NF + 64 <= ZP).
    { pose proof (iv_apart ZP 112 NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sZ v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    assert (DNS : S + 7176 <= NF \/ NF + 64 <= S).
    { pose proof (iv_apart S 7176 NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sS v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    assert (DfN : NF + 64 <= FA \/ FA + 504 <= NF) by lia.
    pose proof (fp_frame472 v RNG FP C) as Rf.
    pose proof (fp_obj _ _ FP NF IB_NFR ltac:(first [ unfold ib_objs; cbn [In]; right; left; reflexivity | cbn; tauto ])) as Rn.
    unfold IB_NFR in Rn.
    pose proof (fp_ZP v RNG FP) as Rz. pose proof (fp_S v RNG FP) as Rs.
    pose proof (fp_shZP v RNG FP C) as Rzs. pose proof (fp_shS v RNG FP C) as Rss.
    pose proof (sh_rng_div RNG NF IB_NFR
                  (fp_sh _ _ FP NF IB_NFR ltac:(first [ left; unfold ib_objs; cbn [In]; right; left; reflexivity
                                                      | left; cbn; tauto ]))) as Rns.
    unfold shlo, shln, IB_NFR in Rns.
    replace ((NF + 64 - 1) / 2 ^ 3 - NF / 2 ^ 3 + 1) with 8 in Rns by (clear - CNF3; Z.div_mod_to_equations; lia).
    pose proof (sh8_apart NF FA 504 FA (FA + 504) Am_N Am_F ltac:(lia) ltac:(lia) ltac:(lia)) as DFsh.
    pose proof (sh8_apart NF NF 64 NF (NF + 64) Am_N Am_N ltac:(lia) ltac:(lia) ltac:(lia)) as DNsh.
    pose proof (sh8_apart NF ZP 112 ZP (ZP + 112) Am_N Am_Z ltac:(lia) ltac:(lia) ltac:(lia)) as DZsh.
    pose proof (sh8_apart NF S 7176 S (S + 7176) Am_N Am_S ltac:(lia) ltac:(lia) ltac:(lia)) as DSsh.
    assert (ShN : shadow_of NF = nfsh NF) by (unfold nfsh; rewrite ShadowSym.shadow_of_div; reflexivity).
    rewrite ShN in MSN |- *. unfold mapped in *.
    assert (DZ : forall a n, amem_rng a n -> disj_franges [(a, n)] (shadow_of ZP) (Z.of_nat (nshz ZP 112)))
      by (intros a n Ha; exact (shadow_rng_apart a n ZP 112 Ha Am_Z ltac:(lia))).
    assert (DS : forall a n, amem_rng a n -> disj_franges [(a, n)] (shadow_of S) (Z.of_nat (nshz S 7176)))
      by (intros a n Ha; exact (shadow_rng_apart a n S 7176 Ha Am_S ltac:(lia))).
    assert (AmAny : forall a n, (FA <= a /\ a + n <= FA + 504) \/ (ZP <= a /\ a + n <= ZP + 112)
                                \/ (S <= a /\ a + n <= S + 7176) \/ (NF <= a /\ a + n <= NF + 64) -> amem_rng a n).
    { intros a n Ha. unfold amem_rng in *.
      destruct Ha as [Ha|[Ha|[Ha|Ha]]]; [destruct Am_F as [A|A] | destruct Am_Z as [A|A] | destruct Am_S as [A|A]
                                         | destruct Am_N as [A|A]]; lia. }
    clear Am_C Am_F0.
    assert (S8 : S mod 8 = 0) by (clear - CS3; Z.div_mod_to_equations; lia).
    assert (NS : 0 <= NF / 2 ^ 3 < 2 ^ 44) by (clear - CNF1 CNF2 Ei; Z.div_mod_to_equations; lia).
    hide_disj.
    destruct (ib_ea1 RNG Mm R FA NF H9 H10 H23 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) CNF3 DfN
                ltac:(unfold nfsh; unfold hid in DFsh; lia) ltac:(unfold nfsh; unfold hid in DNsh; lia)
                ltac:(intros x Hx; apply MF; lia) ltac:(intros x Hx; apply MN; lia) MSN Rf Rn Rns)
      as (R1 & M1 & MS1 & R1_15 & R1_14 & R1_13 & FR1 & C496 & CSH4 & AG1 & G1).
    unfold nfsh in *.
    assert (Z1 : shz0 s6a_segs M1 ZP 112) by sh_tr AG1 Z0 DZ AmAny.
    assert (S1 : shz0 s6a_segs M1 S 7176) by sh_tr AG1 S0 DS AmAny.
    clear Z0 S0.
    assert (CNN1 : NIN <> 0 -> cell s6a_segs M1 (ZP + 8) 4 NN)
      by (intros N1; eapply cell_agree_out; [exact AG1 | disjL | lia | lia | exact (CNN N1)]).
    clear CNN.
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    do 2 (try tr_cell1 Mm M1 AG1).
    tr_cells Mm M1 AG1. tr_mapped Mm M1 G1.
    destruct (ib_ea2 RNG M1 R1 FA ZP S ltac:(keepr; exact H9) ltac:(keepr; exact H18) ltac:(keepr; exact H23)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) CZ3 ltac:(lia) ltac:(lia) S8 DfZ Am_F Am_Z Z1
                ltac:(assumption) ltac:(wr) ltac:(wr) Rf Rz Rzs)
      as (R2 & M2 & MS2 & R2_5 & R2_16 & FR2 & C208 & CZ48 & AG2 & G2).
    assert (Z2 : shz0 s6a_segs M2 ZP 112) by sh_tr AG2 Z1 DZ AmAny.
    assert (S2 : shz0 s6a_segs M2 S 7176) by sh_tr AG2 S1 DS AmAny.
    clear Z1 S1.
    assert (CNN2 : NIN <> 0 -> cell s6a_segs M2 (ZP + 8) 4 NN)
      by (intros N1; eapply cell_agree_out; [exact AG2 | disjL | lia | lia | exact (CNN1 N1)]).
    clear CNN1.
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    tr_cells M1 M2 AG2. tr_mapped M1 M2 G2.
    destruct (ib_ea3 RNG M2 R2 FA ZP S ltac:(keepr; exact H9) R2_5 ltac:(keepr; exact H18) ltac:(keepr; exact H23)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DfZ DfS DZS Am_F Am_Z Am_S Z2 S2
                ltac:(wr) ltac:(wr) ltac:(wr) Rf Rz Rs Rzs Rss)
      as (R3 & M3 & MS3 & FR3 & C392 & C384 & C224 & C280 & C64 & CS8 & C216 & CS12 & C288 & C296 & CS76 & C248
          & AG3 & G3).
    assert (Z3 : shz0 s6a_segs M3 ZP 112) by sh_tr AG3 Z2 DZ AmAny.
    assert (S3 : shz0 s6a_segs M3 S 7176) by sh_tr AG3 S2 DS AmAny.
    clear Z2 S2.
    assert (CNN3 : NIN <> 0 -> cell s6a_segs M3 (ZP + 8) 4 NN)
      by (intros N1; eapply cell_agree_out; [exact AG3 | disjL | lia | lia | exact (CNN2 N1)]).
    clear CNN2.
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    tr_cells M2 M3 AG3. tr_mapped M2 M3 G3.
    destruct (ib_eb0 RNG M3 R3 FA ZP S NF NIN NN ltac:(keepr; exact H9) ltac:(keepr; exact H18)
                ltac:(keepr; exact R2_5) ltac:(keepr; exact R1_15) ltac:(keepr; exact H23)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hnin Hnn
                DfS DfZ DfN DNZ DNS Am_F Am_Z Am_S Am_N Z3 S3 ltac:(assumption) CNN3 ltac:(wr) ltac:(wr)
                Rf Rz Rzs Rs Rss Rn)
      as (R4 & M4 & MS4 & R4_24 & R4_17 & R4_12 & R4_10 & FR4 & CN32 & C312 & AG4 & G4).
    assert (S4 : shz0 s6a_segs M4 S 7176) by sh_tr AG4 S3 DS AmAny.
    clear Z3 S3 CNN3.
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    tr_cells M3 M4 AG4. tr_mapped M3 M4 G4.
    destruct (ib_eb1 RNG M4 R4 FA ZP S NF W ws ltac:(keepr; exact H9) ltac:(keepr; exact R2_5)
                ltac:(keepr; exact H23) ltac:(keepr; exact R2_16) R4_10 R4_12 ltac:(keepr; exact R1_15)
                ltac:(keepr; exact R1_14) ltac:(keepr; exact R1_13)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HW Hws DfS Am_F Am_S
                S4 ltac:(assumption) ltac:(assumption) ltac:(wr) Rf Rs Rss)
      as (R5 & M5 & MS5 & R5_25 & R5_21 & FR5 & C200 & C256 & C120 & C128 & C136 & C344 & C336 & C320 & C328 & C376
          & C232 & C192 & C400 & C416 & AG5 & G5).
    clear S4.
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    tr_cells M4 M5 AG5. tr_mapped M4 M5 G5.
    destruct (ib_eb2 RNG M5 R5 FA ZP S ltac:(keepr; exact H9) ltac:(keepr; exact R2_5) ltac:(keepr; exact H18)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(wr) Rf)
      as (R6 & M6 & MS6 & R6_12 & FR6 & C48 & C80 & C464 & C440 & C72 & C16 & C240 & C184 & C408 & C104 & C24 & C160
          & C304 & C96 & C152 & C40 & C168 & AG6 & G6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    tr_cells M5 M6 AG6. tr_mapped M5 M6 G6.
    destruct (ib_eb3 RNG M6 R6 FA S NF ltac:(keepr; exact H9) R6_12 ltac:(keepr; exact R4_17)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(wr) Rf)
      as (R7 & M7 & MS7 & R7_28 & FR7 & C368 & C144 & C432 & C424 & C32 & C472 & AG7 & G7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    tr_cells M6 M7 AG7.
    exists R7, M7.
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
                     (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4
                     (mstepsF_trans s6a_segs RNG _ _ _ MS5 (mstepsF_trans s6a_segs RNG _ _ _ MS6 MS7))))))|].
    split; [keepr; exact H2|]. split; [keepr; exact H8|]. split; [keepr; exact H9|]. split; [keepr; exact H23|].
    split; [keepr; exact R4_17|]. split; [exact R7_28|].
    split; [keepr; exact R5_25|]. split; [keepr; exact R5_21|]. split; [keepr; exact R4_24|].
    split; [keepr; reflexivity|]. split; [keepr; reflexivity|]. split; [keepr; reflexivity|].
    split.
    { intros o c Hin. unfold ib_fslots in Hin. cbn [In] in Hin.
      repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-;
                                         first [assumption | match goal with |- ?G => idtac "SLOT-E3" G end; fail]|]).
      contradiction. }
    split; [assumption|]. split; [assumption|].
    split; [replace (shadow_of (NF + 32)) with (NF / 2 ^ 3 + 2147450880 + 4)
              by (rewrite ShadowSym.shadow_of_div; clear - CNF3; Z.div_mod_to_equations; lia); assumption|].
    do 5 (split; [assumption|]).
    split.
    { intros x Hx. cbn [in_franges] in Hx.
      rewrite (AG7 x ltac:(cbn [in_franges]; lia)), (AG6 x ltac:(cbn [in_franges]; lia)),
        (AG5 x ltac:(cbn [in_franges]; lia)), (AG4 x ltac:(cbn [in_franges]; lia)), (AG3 x ltac:(cbn [in_franges]; lia)),
        (AG2 x ltac:(cbn [in_franges]; lia)), (AG1 x ltac:(cbn [in_franges]; lia)).
      reflexivity. }
    intros x Hx. apply G7, G6, G5, G4, G3, G2, G1, Hx.
  Qed.
End Ent.
End FXG.
