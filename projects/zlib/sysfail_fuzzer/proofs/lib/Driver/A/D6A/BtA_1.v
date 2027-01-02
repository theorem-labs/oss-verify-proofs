(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate BtA_1 to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/BuildTree6u_1.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Tree Require Result PriorityQueue.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Local Ltac symex_read_hook ::=
  first [ sh_rd
        | lazymatch goal with
          | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
              match v with
              | hv ?h ?i =>
                  match goal with H : cells sg m ?P 4 4%nat ?len (arr_get h) |- _ =>
                    eapply (hv_read sg m P len h i a H); [lia | arr_range_auto | lia] end
              | pb ?t ?i =>
                  match goal with H : cells sg m ?P 4 2%nat ?len (arr_get t) |- _ =>
                    eapply (pb_read4 sg m P len t i a H); [lia | arr_range_auto | lia] end
              | wb ?d ?i =>
                  match goal with H : cells sg m ?P 1 1%nat ?len (arr_get d) |- _ =>
                    eapply (wb_read1 sg m P len d i a H); [lia | arr_range_auto | lia] end
              | _ =>
              match goal with
              | H : cell sg m a n _ |- _ =>
                  eapply (cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto; lia
              | H : cells sg m ?P 1 1%nat ?len ?f |- _ =>
                  eapply (bytes_read_at sg m P len f (a - P) a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              | H : cells sg m ?P 2 2%nat ?len ?f |- _ =>
                  eapply (u16_read_at sg m P len f ((a - P) / 2) a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              | H : cells sg m ?P 4 4%nat ?len ?f |- _ =>
                  eapply (u32_read_at sg m P len f ((a - P) / 4) a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              | H : cells sg m ?P 4 2%nat ?len ?f |- _ =>
                  eapply (fc_read_at sg m P len f ((a - P) / 4) a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end end
          end ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition BT_FRAME6a : Z := 4608.

Record BTHa (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
       (ds : deflate_state) (ra : word) (sp sa : Z) (RNG : footprint) : Prop := {
  bta_ret : ret_ok ra;
  bta_L : BRH F S p PBL;
  bta_FS : sub_franges F S dsl_SIZE;
  bta_al : S mod 8 = 0;
  bta_fr : call_frame F mem S (p_pending_buf p) PBL sp BT_FRAME6a;
  bta_br : BR6a F mem0 S p PBL mem ds;
  bta_rod : trees_rod_clearA mem;
  bta_shz : shz0 s6a_segs mem S dsl_SIZE;
  bta_amS : amem_rng S dsl_SIZE;
  bta_amF : amem_rng (sp - BT_FRAME6a) BT_FRAME6a;
  bta_sa : sa mod 32 = 0 /\ sp - 320 <= sa <= sp - 288;
  bta_rI : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo);
  bta_rF : rng RNG (sp - BT_FRAME6a) BT_FRAME6a;
  bta_rS : rng RNG S dsl_SIZE;
  bta_rSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) }.

Lemma shadow_disj_list : forall (G : franges) P len,
  Forall (fun r => amem_rng (fst r) (snd r)) G -> amem_rng P len -> 0 < len ->
  disj_franges G (shadow_of P) (Z.of_nat (nshz P len)).
Proof.
  induction G as [|[a n] G IH]; intros P len HG HP Hl; [apply disj_franges_nil|].
  inversion HG as [|? ? Ha HG']; subst. intros x Hx [H|H].
  - exact (shadow_rng_apart a n P len Ha HP Hl x Hx (or_introl H)).
  - exact (IH P len HG' HP Hl x Hx H).
Qed.

Definition apz (a n b m : Z) : Prop := a + n <= b \/ b + m <= a.

Lemma apz_sub : forall a n b m x k y l,
  apz a n b m -> a <= x -> x + k <= a + n -> b <= y -> y + l <= b + m -> x + k <= y \/ y + l <= x.
Proof. unfold apz. intros. lia. Qed.
Lemma apz_sub' : forall a n b m x k y l,
  apz a n b m -> b <= x -> x + k <= b + m -> a <= y -> y + l <= a + n -> x + k <= y \/ y + l <= x.
Proof. unfold apz. intros. lia. Qed.

Lemma cell_write_same_eqmA : forall M a b (w : nat) v v',
  b = a -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> Z_to_le_bytes w v' = Z_to_le_bytes w v ->
  cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> Ha Hw E0. rewrite E0. apply cell_write_same; assumption. Qed.

Lemma shadow_apz : forall a n b m k,
  amem_rng a n -> amem_rng b m -> 0 <= k -> 8 * k <= n + 7 -> apz (a / 2 ^ 3 + 2147450880) k b m.
Proof. unfold amem_rng, apz, SHB, HIGHMEM_LO. intros. Z.div_mod_to_equations. lia. Qed.

Lemma bt_shz_rng_div : forall RNG P n, 0 <= P -> 0 < n -> rng RNG (shadow_of P) (Z.of_nat (nshz P n)) ->
  rng RNG (P / 2 ^ 3 + 2147450880) ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
Proof.
  intros RNG P n HP Hn H. unfold shadow_of, nshz, SHB in H. rewrite !Z.shiftr_div_pow2 in H by lia.
  rewrite Z2Nat.id in H by (Z.div_mod_to_equations; lia). exact H.
Qed.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp sa : Z).
Variable (t : tree_id).
Variable (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).
Local Abbreviation U := (bt_upd ds t).

Hypothesis HH : BTHa F mem0 mem S p PBL ds ra sp sa RNG.

Let HLb : BRH F S p PBL := bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := bta_al _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp BT_FRAME6a := bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : amem_rng (sp - BT_FRAME6a) BT_FRAME6a := bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 320 <= sa <= sp - 288 := bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) := bta_rSs _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

Local Abbreviation tsize_elems := (BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (BuildTree6u_1.elems_range t).
Local Abbreviation toff_mod4 := (BuildTree6u_1.toff_mod4 t).
Local Abbreviation stF := (BuildTree6u_1.stF t).
Local Abbreviation FB := BuildTree6u_1.FB.

Definition GB : franges := [(S, dsl_SIZE)].

Definition CI (m1 m : word -> option byte) (X : deflate_state) : Prop :=
  Tree.PriorityQueue.workspace BRm trees_rod_clearA GB (sp - BT_FRAME6a) BT_FRAME6a m1 m X.

Lemma GB_am : Forall (fun r => amem_rng (fst r) (snd r)) GB.
Proof.
  pose proof Hsa as Hsa'. pose proof HAS as HAS'. pose proof HAF as HAF'.
  unfold GB, amem_rng, BT_FRAME6a, dsl_SIZE in *.
  repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
Qed.

Lemma ci_shz : forall m1 m X, CI m1 m X -> shz0 s6a_segs m1 S dsl_SIZE -> shz0 s6a_segs m S dsl_SIZE.
Proof.
  intros m1 m X (_ & _ & HAG & _) H.
  apply (shz0_agree s6a_segs GB m1 m S dsl_SIZE HAG); [| exact H].
  apply shadow_disj_list; [exact GB_am | exact HAS | unfold dsl_SIZE; lia].
Qed.

Definition LOC (m : word -> option byte) (Fv FBa : Z) : Prop :=
  cell s6a_segs m (sa + 120) 8 (S + 2047) /\ cell s6a_segs m (sa + 144) 8 S /\ cell s6a_segs m (sa + 152) 8 (S + 5920)
  /\ cell s6a_segs m (sa + 128) 8 (S + dsc_off t) /\ cell s6a_segs m (sa + 64) 8 Fv
  /\ cell s6a_segs m (sa + 56) 8 (FBa / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (sa + 88) 8 ((S + dsc_off t) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (sa + 96) 8 ((S + dsc_off t + 16) / 2 ^ 3 + 2147450880)
  /\ cell s6a_segs m (sa + 104) 8 (S + dsc_off t + 16).

Lemma LOC_keep : forall m1 m Fv FBa, agree_out GB m1 m -> LOC m1 Fv FBa -> LOC m Fv FBa.
Proof.
  intros m1 m Fv FBa HAG (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9).
  pose proof Hcf as (Hsp' & _ & _ & HfS & _). pose proof Hsa as Hsa'.
  unfold BT_FRAME6a, dsl_SIZE in Hsp', HfS.
  assert (Ho : forall a, sa <= a -> a + 8 <= sa + 184 ->
                forall v, cell s6a_segs m1 a 8 v -> cell s6a_segs m a 8 v).
  { intros a Ha1 Ha2 v Hc.
    apply (cell_agree_out s6a_segs GB m1 m a 8 v HAG); [| lia | cbn; lia | exact Hc].
    intros x Hx [H|[]]; cbn in H; unfold dsl_SIZE in *; lia. }
  repeat split; (apply Ho; [lia | lia | assumption]).
Qed.

Lemma spill_keep : forall m1 m a v, agree_out GB m1 m -> sa <= a -> a + 8 <= sa + 184 ->
  cell s6a_segs m1 a 8 v -> cell s6a_segs m a 8 v.
Proof.
  intros m1 m a v HAG Ha1 Ha2 Hc.
  pose proof Hcf as (Hsp' & _ & _ & HfS & _). pose proof Hsa as Hsa'.
  unfold BT_FRAME6a, dsl_SIZE in Hsp', HfS.
  apply (cell_agree_out s6a_segs GB m1 m a 8 v HAG); [| lia | cbn; lia | exact Hc].
  intros x Hx [H|[]]; cbn in H; unfold dsl_SIZE in *; lia.
Qed.

Lemma HRS' : rng RNG S 5968.
Proof. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply bt_shz_rng_div; [lia | lia | exact HRSs]. Qed.

Local Ltac clear_nonarith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch T with
             | _ <= _ => fail | _ < _ => fail | @eq Z _ _ => fail | _ /\ _ => fail | _ \/ _ => fail | _ <> _ => fail
             | _ => lazymatch type of T with Prop => clear H end
             end
         end.
Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  clear_nonarith; Z.div_mod_to_equations; lia.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac bnd := first [lia | div_lia0].

Local Ltac apz_fast :=
  lazymatch goal with
  | |- _ \/ _ =>
      match goal with H : apz _ _ _ _ |- _ =>
        let X := fresh "X" in pose proof H as X; unfold apz in X; solve [clear - X; lia] end
  end.
Local Ltac apz_lia_full :=
  lazymatch goal with
  | |- _ \/ _ =>
      match goal with H : apz _ _ _ _ |- _ =>
        let X := fresh "X" in pose proof H as X; unfold apz in X; solve [lia] end
  end.
Local Ltac apz_lia := first [ apz_fast | apz_lia_full ].
Local Ltac apz_div :=
  lazymatch goal with
  | |- _ \/ _ =>
      match goal with H : apz _ _ _ _ |- _ =>
        let X := fresh "X" in pose proof H as X; unfold apz in X; solve [Z.div_mod_to_equations; lia] end
  end.

Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          first [ eapply (rng_acc_litZ _ _ _ _ _ _ HRSd); [reflexivity | lia | div_lia0]
                | match goal with H : rng RNG _ _ |- _ =>
                    eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0] end ]
      | _ => first [ acc_by HRS' | match goal with H : rng RNG _ _ |- _ => acc_by H end ]
      end
  end.

Local Ltac nf := cbn [BuildTree6u_1.stF].
Local Ltac vfix :=
  repeat match goal with H : hv ?hh ?e = _ |- context [hv ?hh ?e] => rewrite !H end;
  repeat match goal with
         | H : pb ?a ?e = _ |- context [pb ?a ?e] => rewrite !H
         | H : wb ?a ?e = _ |- context [wb ?a ?e] => rewrite !H
         end.

Local Ltac side_closer :=
  try solve [ assumption
            | nf; vfix; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia | reflexivity
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | sh_rd
            | sh_sep
            | nf; symex_read_auto
            | nf; vfix; symex_read_auto
            | nf; vfix; symex_store_auto
            | nf; vfix; symex_sok_auto
            | change (2 ^ 3) with 8 in *; zcond_close
            | intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia]
            | symexF_acc
            | apz_lia
            | apz_div
            | div_lia0 ].

 
Local Ltac clear_disj := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac sxF_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sxF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sxF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_acc := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sxF_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sxF_pins_pre :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sxF_vb_pre := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sxF_fb_pre :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sxF_sok_pre :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sxF_acc_pre := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.

Local Ltac run_with C vb fuel dirs rds pins pv FC DL HP DP BC :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (stF FC DL HP DP BC) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run_with_open C vb fuel dirs rds pins pv FC DL HP DP BC :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (stF FC DL HP DP BC) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.


Local Ltac open_ci HC HZ :=
  let HSZ := fresh "HSZ" in pose proof (ci_shz _ _ _ HC HZ) as HSZ; unfold dsl_SIZE in HSZ;
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  pose proof (Tree.Result.read (Tree.PriorityQueue.locals HC)) as HAG;
  destruct HC as (HB & HRC & _ & MF); unfold mapped in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C := fresh "C" in
  pose proof (BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as C;
  let CFC := fresh "CFC" in let CDL := fresh "CDL" in let CHP := fresh "CHP" in let CDP := fresh "CDP" in let CBC := fresh "CBC" in
  let Chl := fresh "Chl" in let Chm := fresh "Chm" in let Copt := fresh "Copt" in let Cstat := fresh "Cstat" in let Cmc := fresh "Cmc" in
  destruct C as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc);
  clear Hsc Har;
  let HAS' := fresh "HAS'" in pose proof HAS as HAS';
  let HASu := fresh "HASu" in pose proof HAS as HASu; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HASu;
  let HS8' := fresh "HS8'" in pose proof HS8 as HS8';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Htm := fresh "Htm" in pose proof toff_mod4 as Htm;
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hsp' := fresh "Hsp'" in pose proof (proj1 Hcf) as Hsp';
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa'.

Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold GB;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_later;
                      apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac rod_tower HRC MS MP MF :=
  apply (trees_rod_clearA_wr _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              first [apply MS; lia | apply MP; lia | apply MF; lia]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.

Local Ltac oth HFf :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold dsl_SIZE in *; lia | eapply sub_franges_mono; [exact HFf | lia | lia] ].

Local Ltac reg1 HR Hfr :=
  first [ lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf; vfix;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; assumption
                  | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true =>
                      apply bv_eq; vm_compute; reflexivity end end end
                  | idtac ] end ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac ci_tower HB HRC HAG MS MP MF HFf M ks :=
  br_fwdT HB M ks ltac:(oth HFf);
  lazymatch goal with
  | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
      split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity
             | split; [ rod_tower HRC MS MP MF
                      | split; [ ag_tower HAG
                               | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                 repeat (apply wbytes_grows); apply MF; exact Hx ] ] ]
  end.

Local Ltac blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf ks tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [ ci_tower HB HRC HAG MS MP MF HFf M ks | tregs ]
  end.

Definition L1H : Z := (addr! (AddrAS.f_build_tree + 0x254)).
Definition L1X : Z := (addr! (AddrAS.f_build_tree + 0x318)).
Definition btC1 : cfg := CFG FB [] [EVar 1%nat] [L1H; L1X] [].

Definition VB1 : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 300); (35%nat, 600); (36%nat, 600)].

Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with btC1 VB1 fuel dirs rds pins pv FC DL HP DP BC.
Local Ltac run_open fuel dirs rds pins pv FC DL HP DP BC := run_with_open btC1 VB1 fuel dirs rds pins pv FC DL HP DP BC.

Definition L1REGS (R : bvmap 5 word) (n mc : Z) : Prop :=
  getr R 5 = zw n /\ getr R 6 = zw (S + 3008) /\ getr R 7 = zw (S + 5308 + n) /\ getr R 31 = zw (T + 4 * n + 2)
  /\ getr R 12 = zw (S + 5308 + n) /\ getr R 27 = zw mc /\ getr R 19 = zw (E - n) /\ getr R 13 = zw (T + 4 * n)
  /\ getr R 11 = zw (S + 5300) /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 26 = zw 2147450880
  /\ getr R 15 = zw 4.

Definition L1P : list (Z * expr) :=
  [(5, EVar 35); (6, EAdd (EVar 32) (ELit 3008)); (7, EAdd (EAdd (EVar 32) (ELit 5308)) (EVar 35));
   (31, EAdd (EAdd (EVar 33) (EShl (EVar 35) 2)) (ELit 2)); (12, EAdd (EAdd (EVar 32) (ELit 5308)) (EVar 35));
   (19, ESub (EVar 34) (EVar 35)); (13, EAdd (EVar 33) (EShl (EVar 35) 2)); (11, EAdd (EVar 32) (ELit 5300));
   (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); (26, ELit 2147450880); (15, ELit 4)].

Definition CLOB1 : list reg := [5; 7; 10; 12; 13; 14; 19; 21; 27; 31]%bv.

Local Abbreviation X0 := (BuildTree6u_1.X0 ds t).
Local Abbreviation dsc_off_val := (BuildTree6u_1.dsc_off_val t).

Definition btC0 : cfg := CFG FB [] [EVar 1%nat] [L1H] [].

Definition VB0 : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 300); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63);
                            (37%nat, 2 ^ 64); (38%nat, 2 ^ 63); (39%nat, 2 ^ 32); (40%nat, 2 ^ 32)].
Definition PP0 : list (Z * expr) :=
  [(25, EVar 36); (18, EVar 38); (19, EVar 32); (26, ELit 2147450880); (9, EVar 35); (15, EVar 37)].



Local Ltac peel M n :=
  lazymatch n with
  | Datatypes.O => constr:(M)
  | Datatypes.S ?n' => lazymatch M with wbytes ?M1 _ _ => peel M1 n' end
  end.
Local Ltac br_rec_from HB Mi M ks oth :=
  tryif constr_eq M Mi then
    lazymatch Mi with
    | wbytes _ (zw _) _ => idtac
    | _ =>
      let H := fresh "HBT" in
      lazymatch type of HB with
      | BR _ _ _ _ _ _ _ _ _ _ (bt_upd _ _ _ _ _ _ _ _ _ _ _ _) => pose proof HB as H
      | BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL _ ?s =>
          lazymatch goal with
          | |- context [bt_upd _ ?t _ _ _ _ _ _ _ _ _ _] => pose proof (BRT_start sg AL AD AB F mem0 S p PBL s t _ HB) as H
          end
      end
    end
  else
    lazymatch M with
    | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          br_rec_from HB Mi M1 rest oth;
          lazymatch goal with
          | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 (bt_upd _ _ _ _ _ _ _ _ _ _ _ _),
            HL : BRH ?F ?S ?p ?PBL, HFS : sub_franges ?F ?S dsl_SIZE |- _ =>
              let H2 := fresh "HBT" in
              lazymatch k with
              | KOther =>
                  pose proof (BRT_other sg AL AD AB F mem0 S p PBL HL _ _ M1 _ _ _ _ _ _ _ _ _ _ a bs H1) as H2;
                  specialize (H2 ltac:(oth) ltac:(oth) ltac:(oth) ltac:(oth) ltac:(oth))
              | _ => lazymatch bs with Z_to_le_bytes _ ?v => brT_one H1 H2 sg F mem0 S p PBL HL HFS M1 a v k end
              end;
              clear H1
          end
      end
    end.
Local Ltac br_chunk HB M ks n i j oth :=
  let di := eval compute in (Nat.sub n i) in
  let dj := eval compute in (Nat.sub n j) in
  let Mi := peel M di in
  let Mj := peel M dj in
  let kk := eval cbv [List.rev List.app List.firstn List.skipn Nat.sub] in (List.rev (List.firstn (Nat.sub j i) (List.skipn i ks))) in
  br_rec_from HB Mi Mj kk oth.

Local Ltac oth0 HFf HFB HFBs :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ unfold dsl_SIZE; apz_fast | lia | unfold dsl_SIZE in *; lia | unfold dsl_SIZE; apz_lia_full
        | eapply sub_franges_mono; [exact HFf | lia | lia]
        | eapply sub_franges_mono; [exact HFB | lia | lia]
        | eapply sub_franges_mono; [exact HFBs | lia | lia] ].

Definition P2REGS (R : bvmap 5 word) (FBa : Z) : Prop :=
  getr R 9 = zw sa /\ getr R 18 = zw T /\ getr R 16 = zw (STP R6a t) /\ getr R 20 = zw (S + 5912)
  /\ getr R 24 = zw (S + 5304) /\ getr R 30 = zw ((S + 5304) / 2 ^ 3 + 2147450880) /\ getr R 25 = zw FBa
  /\ getr R 29 = zw E.

Definition WP2 (FBa : Z) : franges :=
  [(FBa, 24); (FBa / 2 ^ 3 + 2147450880, 12); (sa + 56, 128); (S, dsl_SIZE)].

Definition CLOBP2 : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 24; 27; 28; 29; 30; 31]%bv.

Lemma pro2 : forall regs m FBa Fv,
  BRm m ds -> trees_rod_clearA m -> shz0 s6a_segs m S dsl_SIZE -> shz0 s6a_segs m (SDAa t) 32 ->
  mapped m (sp - BT_FRAME6a) BT_FRAME6a -> mapped m FBa 24 -> mapped m (FBa / 2 ^ 3 + 2147450880) 12 ->
  FBa mod 32 = 0 -> AddrAS.img_hi <= FBa -> amem_rng FBa 96 ->
  apz S 5968 FBa 96 -> apz PB PBL FBa 96 -> apz FBa 96 sa 184 ->
  apz S 5968 (FBa / 2 ^ 3 + 2147450880) 12 -> apz PB PBL (FBa / 2 ^ 3 + 2147450880) 12 ->
  sub_franges F FBa 24 -> sub_franges F (FBa / 2 ^ 3 + 2147450880) 12 ->
  rng RNG FBa 24 -> rng RNG (FBa / 2 ^ 3 + 2147450880) 12 ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (AddrAS.d_static_l_desc / 2 ^ 3 + 2147450880) 25 ->
  getr regs 25 = zw FBa -> getr regs 15 = zw Fv -> getr regs 9 = zw sa -> getr regs 18 = zw (S + dsc_off t) ->
  getr regs 19 = zw S -> getr regs 26 = zw 2147450880 -> 0 <= Fv < 2 ^ 64 ->
  exists R m1,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0xac)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAS.f_build_tree + 0x254)) : word) m1 s6a_rom)
    /\ CI m1 m1 X0
    /\ L1REGS R 0 (-1)
    /\ LOC m1 Fv FBa
    /\ P2REGS R FBa
    /\ agree_out (WP2 FBa) m m1
    /\ (forall r : reg, reg_in r CLOBP2 = false -> getr R r = getr regs r).
Proof.
  intros regs m FBa Fv HB0 HRC HSZ HSD MF MFB MFS H32 Himg HAFB Hap1 Hap2 Hap3 Hap4 Hap5 HFB HFBs RFB RFBs HRI HRIs
         P25 P15 P9 P18 P19 P26 HFv.
  pose proof HLb as (HS' & HPB' & HD & _). unfold dsl_SIZE in HS', HD, HSZ.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  pose proof (BRT_start s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc F mem0 S p PBL ds t m HB0)
    as HB.
  destruct (BRT_desc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as (Cdyn & Csd).
  replace (match t with TL => AddrAS.d_static_l_desc | TD => AddrAS.d_static_d_desc | TB => AddrAS.d_static_bl_desc end)
    with (SDAa t) in Csd by (destruct t; reflexivity).
  destruct (sdescA_cells s6a_segs m trodA_ok6a HRC t) as (Cst & Cex & Cbase & Celems & Cml).
  pose proof (mapped_rodA_apart s6a_segs m S 5968 trodA_ok6a HRC MS ltac:(lia) ltac:(lia)) as RODS.
  unfold BT_FRAME6a in MF. unfold mapped in MF, MFB, MFS.
  pose proof (mapped_rodA_apart s6a_segs m (sp - 4608) 4608 trodA_ok6a HRC MF) as RODF.
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP). unfold BT_FRAME6a, dsl_SIZE in Hsp', HFf, HfS, HfP.
  specialize (RODF ltac:(lia) ltac:(lia)). unfold SDL_A in RODS, RODF.
  assert (HSDA : AddrAS.d_static_l_desc <= SDAa t /\ SDAa t + 32 <= AddrAS.d_static_bl_desc + 0x20) by (destruct t; cbn; unfold SDL_A, SDD_A, SDB_A; lia).
  assert (HAD : amem_rng (SDAa t) 32) by (unfold amem_rng, SHB; lia).
  assert (HSTP : 0 <= STP R6a t < 2 ^ 32) by (destruct t; cbn; lia).

  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47)
    by (pose proof HAS as X; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X; lia).
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47)
    by (pose proof HAF as X; unfold amem_rng, SHB, HIGHMEM_LO, BT_FRAME6a in X; lia).
  assert (BFB : FBa + 96 <= 2 ^ 47) by (pose proof HAFB as X; unfold amem_rng, SHB, HIGHMEM_LO in X; lia).
  assert (AP_SP : apz S 5968 PB PBL) by (unfold apz; lia).
  assert (AP_FS : apz (sp - 4608) 4608 S 5968) by (unfold apz; lia).
  assert (AP_FP : apz (sp - 4608) 4608 PB PBL) by (unfold apz; lia).
  assert (AP_SD : apz S 5968 AddrAS.d_static_l_desc 160) by (unfold apz; destruct RODS as [_ X]; lia).
  assert (AP_FD : apz (sp - 4608) 4608 AddrAS.d_static_l_desc 160) by (unfold apz; destruct RODF as [_ X]; lia).
  assert (AP_DB : apz AddrAS.d_static_l_desc 160 FBa 96) by (unfold apz; lia).
  clear RODS RODF HD HfS HfP.
  assert (AP_SSh : apz (S / 2 ^ 3 + 2147450880) 746 (FBa / 2 ^ 3 + 2147450880) 12).
  { pose proof HS8 as X1. pose proof H32 as X2. pose proof Hap1 as X3. pose proof BS as X4. pose proof Himg as X5.
    clear - X1 X2 X3 X4 X5. unfold apz in *. destruct X3; [left | right]; Z.div_mod_to_equations; lia. }
  assert (AP_DSh : apz (SDAa t / 2 ^ 3 + 2147450880) 4 (FBa / 2 ^ 3 + 2147450880) 12).
  { pose proof HSDA as X1. pose proof Himg as X2. clear - X1 X2. unfold apz. left. Z.div_mod_to_equations; lia. }
  pose proof Htt as Htt'. pose proof toff_mod4 as Htm. pose proof elems_range as He. pose proof tsize_elems as Hte.
  pose proof dsc_off_val as (Hdo & Hdo8). pose proof Hsa as Hsa'. pose proof HS8 as HS8'.

  assert (HAS5 : amem_rng S 5968) by exact HAS.
  assert (HAS5' : amem_rng S 5968) by exact HAS.
  assert (HAF5 : amem_rng (sp - 4608) 4608) by exact HAF.
  assert (BFBd : 0 <= FBa / 2 ^ 3 <= 2 ^ 44) by (clear - BFB Himg; Z.div_mod_to_equations; lia).
  pose proof (bta_rF _ _ _ _ _ _ _ _ _ _ _ HH) as HRFw. unfold BT_FRAME6a in HRFw.
  assert (AP_FbW : apz (FBa / 2 ^ 3 + 2147450880) 12 (sp - 4608) 4608)
    by (apply (shadow_apz FBa 96 (sp - 4608) 4608 12); [exact HAFB | exact HAF5 | lia | lia]).
  run_with_open btC0 VB0 120%nat [true; true; true; true; true; true; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 39); RVal (ELit 0); RVal (EVar 33); RVal (ELit 0); RVal (EVar 40);
       RVal (ELit 0); RVal (EVar 34); RVal (ELit 0)]
      PP0 [S; T; E; sa; FBa; Fv; S + dsc_off t; SDAa t; STP R6a t]
      (tree_fc ds t) (tree_dl ds t) (ds_heap ds) (ds_depth ds) (ds_bl_count ds).
  6: sxF_acc_pre.
  5: sxF_sok_pre.
  4: sxF_fb_pre.
  3: sxF_vb_pre.
  2: sxF_pins_pre.
  1: sxF_sc_pre.
  1: first [ solve [ clear_disj; apz_div ] | solve [ apz_div ] ].
  1: first [ solve [ clear_disj; sh_sep ] | solve [ sh_sep ] ].
  1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
  1: solve [ reflexivity ].
  1: first [ solve [ clear_disj; sh_sep ] | solve [ sh_sep ] ].
  1: first [ solve [ clear_disj; apz_div ] | solve [ apz_div ] ].
  1: first [ solve [ clear_disj; sh_sep ] | solve [ sh_sep ] ].
  1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
  1: solve [ reflexivity ].
  1: first [ solve [ clear_disj; apz_lia ] | solve [ apz_lia ] ].
  1: first [ solve [ clear_disj; apz_lia ] | solve [ apz_lia ] ].
  1: first [ solve [ clear_disj; apz_lia ] | solve [ apz_lia ] ].
  1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
  1: first [ solve [ clear_disj; sh_sep ] | solve [ sh_sep ] ].
  1: first [ solve [ clear_disj; apz_lia ] | solve [ apz_lia ] ].
  1: first [ solve [ clear_disj; sh_sep ] | solve [ sh_sep ] ].
  1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
  1: solve [ reflexivity ].
  1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
  1: first [ solve [ clear_disj; sh_sep ] | solve [ sh_sep ] ].
  1: first [ solve [ clear_disj; apz_div ] | solve [ apz_div ] ].
  1: first [ solve [ clear_disj; sh_sep ] | solve [ sh_sep ] ].
  1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
  1: first [ solve [ clear_disj; apz_lia ] | solve [ apz_lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
  1: solve [ reflexivity ].
  1: first [ solve [ clear_disj; sh_sep ] | solve [ sh_sep ] ].
  1: first [ solve [ clear_disj; apz_div ] | solve [ apz_div ] ].
  1: first [ solve [ clear_disj; sh_sep ] | solve [ sh_sep ] ].
  1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
  1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
  1: solve [ reflexivity ].
  1: first [ solve [ clear_disj; sh_sep ] | solve [ sh_sep ] ].
  1: first [ solve [ clear_disj; sh_sep ] | solve [ sh_sep ] ].
  1: first [ solve [ clear_disj; apz_div ] | solve [ apz_div ] ].
  1: first [ solve [ clear_disj; sh_sep ] | solve [ sh_sep ] ].
  1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
  1: solve [ reflexivity ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1-6: solve [ assumption ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
  1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
  1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
  1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
  1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
  1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
  1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 0%nat 1%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 1%nat 2%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 2%nat 3%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 3%nat 4%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 4%nat 5%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 5%nat 6%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 6%nat 7%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 7%nat 8%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 8%nat 9%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 9%nat 10%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 10%nat 11%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 11%nat 12%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 12%nat 13%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 13%nat 14%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 14%nat 15%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 15%nat 16%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 16%nat 17%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 17%nat 18%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 18%nat 19%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 19%nat 20%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 20%nat 21%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 21%nat 22%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 22%nat 23%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 23%nat 24%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 24%nat 25%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 25%nat 26%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    br_chunk HB M [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KHl; KOther; KOther; KHm; KOther; KOther; KOther] 27%nat 26%nat 27%nat ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ first [ exact HB2
                                  | eapply BR_eqst; [exact HB2|]; clear HB2; unfold BuildTree6u_1.X0; st_eqT;
                                    try reflexivity ]
                          | split; [ | split; [apply agree_out_refl|] ] ] |]
      end
  end.
  { apply (trees_rod_clearA_wr _ _ HRC).
    do 5 (try (apply wr_ok_wbytes;
            [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
              | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 5 (try (apply wr_ok_wbytes;
            [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
              | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 5 (try (apply wr_ok_wbytes;
            [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
              | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 5 (try (apply wr_ok_wbytes;
            [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
              | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 5 (try (apply wr_ok_wbytes;
            [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
              | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    do 5 (try (apply wr_ok_wbytes;
            [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
              | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    repeat (apply wr_ok_wbytes;
            [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                first [apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
              | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]).
    apply wr_ok_refl. }
  { unfold mapped. intros x Hx. repeat (apply wbytes_grows). apply MF. unfold BT_FRAME6a in Hx. lia. }
  split.
  { unfold L1REGS; regs_of HR Hfr.

    f_equal. change (2 ^ 3) with 8. clear - HS8'. Z.div_mod_to_equations. lia. }
  split.
  { unfold LOC. repeat split.
    1: repeat (first [ apply cell_write_same_eqmA;
                         [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                       | apply cell_write_other;
                         [ | lia | cbn; lia | lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                           first [lia | apz_lia] ] ]).
    1: repeat (first [ apply cell_write_same_eqmA;
                         [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                       | apply cell_write_other;
                         [ | lia | cbn; lia | lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                           first [lia | apz_lia] ] ]).
    1: repeat (first [ apply cell_write_same_eqmA;
                         [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                       | apply cell_write_other;
                         [ | lia | cbn; lia | lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                           first [lia | apz_lia] ] ]).
    1: repeat (first [ apply cell_write_same_eqmA;
                         [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                       | apply cell_write_other;
                         [ | lia | cbn; lia | lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                           first [lia | apz_lia] ] ]).
    1: repeat (first [ apply cell_write_same_eqmA;
                         [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                       | apply cell_write_other;
                         [ | lia | cbn; lia | lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                           first [lia | apz_lia] ] ]).
    1: repeat (first [ apply cell_write_same_eqmA;
                         [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                       | apply cell_write_other;
                         [ | lia | cbn; lia | lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                           first [lia | apz_lia] ] ]).
    1: repeat (first [ apply cell_write_same_eqmA;
                         [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                       | apply cell_write_other;
                         [ | lia | cbn; lia | lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                           first [lia | apz_lia] ] ]).
    1: repeat (first [ apply cell_write_same_eqmA;
                         [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                       | apply cell_write_other;
                         [ | lia | cbn; lia | lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                           first [lia | apz_lia] ] ]).
    1: repeat (first [ apply cell_write_same_eqmA;
                         [lia | lia | cbn; lia | first [ reflexivity | f_equal; lia ] ]
                       | apply cell_write_other;
                         [ | lia | cbn; lia | lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                         | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                           first [lia | apz_lia] ] ]). }
  split.
  { unfold P2REGS; regs_of HR Hfr. }
  split.
  { do 10 (try (apply agree_out_wbytes;
            [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
              | rewrite ?length_Z_to_le_bytes; unfold WP2;
                first [ apply sub_franges_here; cbn; lia
                      | apply sub_franges_later; apply sub_franges_here; cbn; lia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                        unfold dsl_SIZE; cbn; lia ] ])).
    do 10 (try (apply agree_out_wbytes;
            [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
              | rewrite ?length_Z_to_le_bytes; unfold WP2;
                first [ apply sub_franges_here; cbn; lia
                      | apply sub_franges_later; apply sub_franges_here; cbn; lia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                        unfold dsl_SIZE; cbn; lia ] ])).
    do 10 (try (apply agree_out_wbytes;
            [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
              | rewrite ?length_Z_to_le_bytes; unfold WP2;
                first [ apply sub_franges_here; cbn; lia
                      | apply sub_franges_later; apply sub_franges_here; cbn; lia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                        unfold dsl_SIZE; cbn; lia ] ])).
    repeat (apply agree_out_wbytes;
            [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
              | rewrite ?length_Z_to_le_bytes; unfold WP2;
                first [ apply sub_franges_here; cbn; lia
                      | apply sub_franges_later; apply sub_franges_here; cbn; lia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                        unfold dsl_SIZE; cbn; lia ] ]).
    apply agree_out_refl. }
  fr_weak Hfr.
Qed.

Section Loop1.
Variables (FC BC : arr) (HM OL SL MC : Z).
Local Abbreviation V DL HP HL DP := (U FC DL HP HL HM DP BC OL SL MC).

Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.

Lemma l1_step_c1 : forall regs m1 m DL HP HL DP n mc,
  CI m1 m (V DL HP HL DP) -> shz0 s6a_segs m1 S dsl_SIZE -> 0 <= n < E -> 0 <= HL <= n ->
  arr_len DL = tsize t -> arr_len HP = 573 -> arr_len DP = 573 ->
  L1REGS regs n mc ->
  arr_get FC n = 0 -> n + 1 = E ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x254)) : word) m s6a_rom)
           (mkst R (if n + 1 =? E then ((waddr! (AddrAS.f_build_tree + 0x318)) : word)
                    else ((waddr! (AddrAS.f_build_tree + 0x254)) : word)) m' s6a_rom)
    /\ CI m1 m' (if negb (arr_get FC n =? 0)
                 then V DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0))
                 else V (arr_set DL n (wrap16 0)) HP HL DP)
    /\ L1REGS R (n + 1) (if negb (arr_get FC n =? 0) then n else mc)
    /\ (forall r : reg, reg_in r CLOB1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m DL HP HL DP n mc HC HZ Hn Hhl LDL LHP LDP HR0 Cz0 Ce0.
  open_ci HC HZ.
  destruct HR0 as (P5 & P6 & P7 & P31 & P12 & P27 & P19 & P13 & P11 & P28 & P26 & P15).
  pose proof Hcf as (_ & HFf & _).
  pose proof (RFC n ltac:(rewrite tsize_elems; lia)) as Rn.
  assert (Efc : pb FC n = arr_get FC n) by (unfold pb; apply Z.mod_small; exact Rn).
  destruct (Z.eqb_spec (arr_get FC n) 0) as [CZ|CZ]; destruct (Z.eqb_spec (n + 1) E) as [CE|CE]; cbn [negb].
  all: try (exfalso; first [ exact (Cz0 CZ) | exact (CZ Cz0) | exact (Ce0 CE) | exact (CE Ce0) ]).
  clear Cz0 Ce0.
  run_open 40%nat [false; true; false; true] [RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (ELit 0)] L1P
        [S; T; E; n; HL] FC DL HP DP BC.
    6: sxF_acc_pre.
    5: sxF_sok_pre.
    4: sxF_fb_pre.
    3: sxF_vb_pre.
    2: sxF_pins_pre.
    1: sxF_sc_pre.
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; nf; symex_read_auto ] | solve [ nf; symex_read_auto ] ].
    1: first [ solve [ clear_disj; nf; vfix; assumption ] | solve [ nf; vfix; assumption ] ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; nf; vfix; repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ] | solve [ nf; vfix; repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ] ].
    1-3: solve [ assumption ].
    1: first [ solve [ clear_disj; match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] | solve [ match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] ].
    1-2: solve [ assumption ].
    1: first [ solve [ clear_disj; match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] | solve [ match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] ].
    1-4: solve [ assumption ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl n] ltac:(split; [unfold L1REGS; regs_of HR Hfr | fr_weak Hfr]).
Qed.

Lemma l1_step_c2 : forall regs m1 m DL HP HL DP n mc,
  CI m1 m (V DL HP HL DP) -> shz0 s6a_segs m1 S dsl_SIZE -> 0 <= n < E -> 0 <= HL <= n ->
  arr_len DL = tsize t -> arr_len HP = 573 -> arr_len DP = 573 ->
  L1REGS regs n mc ->
  arr_get FC n = 0 -> n + 1 <> E ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x254)) : word) m s6a_rom)
           (mkst R (if n + 1 =? E then ((waddr! (AddrAS.f_build_tree + 0x318)) : word)
                    else ((waddr! (AddrAS.f_build_tree + 0x254)) : word)) m' s6a_rom)
    /\ CI m1 m' (if negb (arr_get FC n =? 0)
                 then V DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0))
                 else V (arr_set DL n (wrap16 0)) HP HL DP)
    /\ L1REGS R (n + 1) (if negb (arr_get FC n =? 0) then n else mc)
    /\ (forall r : reg, reg_in r CLOB1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m DL HP HL DP n mc HC HZ Hn Hhl LDL LHP LDP HR0 Cz0 Ce0.
  open_ci HC HZ.
  destruct HR0 as (P5 & P6 & P7 & P31 & P12 & P27 & P19 & P13 & P11 & P28 & P26 & P15).
  pose proof Hcf as (_ & HFf & _).
  pose proof (RFC n ltac:(rewrite tsize_elems; lia)) as Rn.
  assert (Efc : pb FC n = arr_get FC n) by (unfold pb; apply Z.mod_small; exact Rn).
  destruct (Z.eqb_spec (arr_get FC n) 0) as [CZ|CZ]; destruct (Z.eqb_spec (n + 1) E) as [CE|CE]; cbn [negb].
  all: try (exfalso; first [ exact (Cz0 CZ) | exact (CZ Cz0) | exact (Ce0 CE) | exact (CE Ce0) ]).
  clear Cz0 Ce0.
  run_open 40%nat [false; true; false; false] [RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (ELit 0)] L1P
        [S; T; E; n; HL] FC DL HP DP BC.
    6: sxF_acc_pre.
    5: sxF_sok_pre.
    4: sxF_fb_pre.
    3: sxF_vb_pre.
    2: sxF_pins_pre.
    1: sxF_sc_pre.
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; nf; symex_read_auto ] | solve [ nf; symex_read_auto ] ].
    1: first [ solve [ clear_disj; nf; vfix; assumption ] | solve [ nf; vfix; assumption ] ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; nf; vfix; repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ] | solve [ nf; vfix; repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ] ].
    1-3: solve [ assumption ].
    1: first [ solve [ clear_disj; match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] | solve [ match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] ].
    1-2: solve [ assumption ].
    1: first [ solve [ clear_disj; match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] | solve [ match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] ].
    1-4: solve [ assumption ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl n] ltac:(split; [unfold L1REGS; regs_of HR Hfr | fr_weak Hfr]).
Qed.

Lemma l1_step_c3 : forall regs m1 m DL HP HL DP n mc,
  CI m1 m (V DL HP HL DP) -> shz0 s6a_segs m1 S dsl_SIZE -> 0 <= n < E -> 0 <= HL <= n ->
  arr_len DL = tsize t -> arr_len HP = 573 -> arr_len DP = 573 ->
  L1REGS regs n mc ->
  arr_get FC n <> 0 -> n + 1 = E ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x254)) : word) m s6a_rom)
           (mkst R (if n + 1 =? E then ((waddr! (AddrAS.f_build_tree + 0x318)) : word)
                    else ((waddr! (AddrAS.f_build_tree + 0x254)) : word)) m' s6a_rom)
    /\ CI m1 m' (if negb (arr_get FC n =? 0)
                 then V DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0))
                 else V (arr_set DL n (wrap16 0)) HP HL DP)
    /\ L1REGS R (n + 1) (if negb (arr_get FC n =? 0) then n else mc)
    /\ (forall r : reg, reg_in r CLOB1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m DL HP HL DP n mc HC HZ Hn Hhl LDL LHP LDP HR0 Cz0 Ce0.
  open_ci HC HZ.
  destruct HR0 as (P5 & P6 & P7 & P31 & P12 & P27 & P19 & P13 & P11 & P28 & P26 & P15).
  pose proof Hcf as (_ & HFf & _).
  pose proof (RFC n ltac:(rewrite tsize_elems; lia)) as Rn.
  assert (Efc : pb FC n = arr_get FC n) by (unfold pb; apply Z.mod_small; exact Rn).
  destruct (Z.eqb_spec (arr_get FC n) 0) as [CZ|CZ]; destruct (Z.eqb_spec (n + 1) E) as [CE|CE]; cbn [negb].
  all: try (exfalso; first [ exact (Cz0 CZ) | exact (CZ Cz0) | exact (Ce0 CE) | exact (CE Ce0) ]).
  clear Cz0 Ce0.
  run_open 40%nat [false; false; false; false; true; true]
        [RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0); RVal (ELit 0)] L1P
        [S; T; E; n; HL] FC DL HP DP BC.
    6: sxF_acc_pre.
    5: sxF_sok_pre.
    4: sxF_fb_pre.
    3: sxF_vb_pre.
    2: sxF_pins_pre.
    1: sxF_sc_pre.
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; nf; symex_read_auto ] | solve [ nf; symex_read_auto ] ].
    1: first [ solve [ clear_disj; nf; vfix; assumption ] | solve [ nf; vfix; assumption ] ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: first [ solve [ clear_disj; div_lia0 ] | solve [ div_lia0 ] ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; div_lia0 ] | solve [ div_lia0 ] ].
    1: first [ solve [ clear_disj; div_lia0 ] | solve [ div_lia0 ] ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; nf; vfix; repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ] | solve [ nf; vfix; repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ] ].
    1-3: solve [ assumption ].
    1: first [ solve [ clear_disj; match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] | solve [ match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] ].
    1-2: solve [ assumption ].
    1: first [ solve [ clear_disj; match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] | solve [ match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] ].
    1-4: solve [ assumption ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KHl; KHeap (HL + 1); KDepth n]
      ltac:(split; [unfold L1REGS; regs_of HR Hfr | fr_weak Hfr]).
Qed.

Lemma l1_step_c4 : forall regs m1 m DL HP HL DP n mc,
  CI m1 m (V DL HP HL DP) -> shz0 s6a_segs m1 S dsl_SIZE -> 0 <= n < E -> 0 <= HL <= n ->
  arr_len DL = tsize t -> arr_len HP = 573 -> arr_len DP = 573 ->
  L1REGS regs n mc ->
  arr_get FC n <> 0 -> n + 1 <> E ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x254)) : word) m s6a_rom)
           (mkst R (if n + 1 =? E then ((waddr! (AddrAS.f_build_tree + 0x318)) : word)
                    else ((waddr! (AddrAS.f_build_tree + 0x254)) : word)) m' s6a_rom)
    /\ CI m1 m' (if negb (arr_get FC n =? 0)
                 then V DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0))
                 else V (arr_set DL n (wrap16 0)) HP HL DP)
    /\ L1REGS R (n + 1) (if negb (arr_get FC n =? 0) then n else mc)
    /\ (forall r : reg, reg_in r CLOB1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m DL HP HL DP n mc HC HZ Hn Hhl LDL LHP LDP HR0 Cz0 Ce0.
  open_ci HC HZ.
  destruct HR0 as (P5 & P6 & P7 & P31 & P12 & P27 & P19 & P13 & P11 & P28 & P26 & P15).
  pose proof Hcf as (_ & HFf & _).
  pose proof (RFC n ltac:(rewrite tsize_elems; lia)) as Rn.
  assert (Efc : pb FC n = arr_get FC n) by (unfold pb; apply Z.mod_small; exact Rn).
  destruct (Z.eqb_spec (arr_get FC n) 0) as [CZ|CZ]; destruct (Z.eqb_spec (n + 1) E) as [CE|CE]; cbn [negb].
  all: try (exfalso; first [ exact (Cz0 CZ) | exact (CZ Cz0) | exact (Ce0 CE) | exact (CE Ce0) ]).
  clear Cz0 Ce0.
  run_open 40%nat [false; false; false; false; true; false]
        [RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0); RVal (ELit 0)] L1P
        [S; T; E; n; HL] FC DL HP DP BC.
    6: sxF_acc_pre.
    5: sxF_sok_pre.
    4: sxF_fb_pre.
    3: sxF_vb_pre.
    2: sxF_pins_pre.
    1: sxF_sc_pre.
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; nf; symex_read_auto ] | solve [ nf; symex_read_auto ] ].
    1: first [ solve [ clear_disj; nf; vfix; assumption ] | solve [ nf; vfix; assumption ] ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: first [ solve [ clear_disj; div_lia0 ] | solve [ div_lia0 ] ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; div_lia0 ] | solve [ div_lia0 ] ].
    1: first [ solve [ clear_disj; div_lia0 ] | solve [ div_lia0 ] ].
    1: first [ solve [ clear_disj; SymEx2Tac.symex_read_auto ] | solve [ SymEx2Tac.symex_read_auto ] ].
    1: solve [ reflexivity ].
    1: first [ solve [ clear_disj; nf; vfix; repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ] | solve [ nf; vfix; repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ] ].
    1-3: solve [ assumption ].
    1: first [ solve [ clear_disj; match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] | solve [ match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] ].
    1-2: solve [ assumption ].
    1: first [ solve [ clear_disj; match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] | solve [ match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; nf; lia | reflexivity | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true => apply bv_eq; vm_compute; reflexivity end end end ] end ] ].
    1-4: solve [ assumption ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] | solve [ intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); div_lia0 ] | solve [ try (split; [lia|]); try (split; [lia|]); div_lia0 ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] | solve [ try (split; [lia|]); try (split; [lia|]); (lazymatch goal with |- ?G => SymEx2Tac.symex_arith_prop G end); lia ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
    1: first [ solve [ clear_disj; try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] | solve [ try (split; [lia|]); try (split; [lia|]); SymEx2Tac.symex_store_auto ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    1: first [ solve [ clear_disj; SymEx2F.symexF_acc ] | solve [ SymEx2F.symexF_acc ] ].
    blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KHl; KHeap (HL + 1); KDepth n]
      ltac:(split; [unfold L1REGS; regs_of HR Hfr | fr_weak Hfr]).
Qed.

Lemma l1_step : forall regs m1 m DL HP HL DP n mc,
  CI m1 m (V DL HP HL DP) -> shz0 s6a_segs m1 S dsl_SIZE -> 0 <= n < E -> 0 <= HL <= n ->
  arr_len DL = tsize t -> arr_len HP = 573 -> arr_len DP = 573 ->
  L1REGS regs n mc ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x254)) : word) m s6a_rom)
           (mkst R (if n + 1 =? E then ((waddr! (AddrAS.f_build_tree + 0x318)) : word)
                    else ((waddr! (AddrAS.f_build_tree + 0x254)) : word)) m' s6a_rom)
    /\ CI m1 m' (if negb (arr_get FC n =? 0)
                 then V DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0))
                 else V (arr_set DL n (wrap16 0)) HP HL DP)
    /\ L1REGS R (n + 1) (if negb (arr_get FC n =? 0) then n else mc)
    /\ (forall r : reg, reg_in r CLOB1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m DL HP HL DP n mc HC HZ Hn Hhl LDL LHP LDP HR0.
  destruct (Z.eq_dec (arr_get FC n) 0) as [CZ|CZ]; destruct (Z.eq_dec (n + 1) E) as [CE|CE].
  - exact (l1_step_c1 regs m1 m DL HP HL DP n mc HC HZ Hn Hhl LDL LHP LDP HR0 CZ CE).
  - exact (l1_step_c2 regs m1 m DL HP HL DP n mc HC HZ Hn Hhl LDL LHP LDP HR0 CZ CE).
  - exact (l1_step_c3 regs m1 m DL HP HL DP n mc HC HZ Hn Hhl LDL LHP LDP HR0 CZ CE).
  - exact (l1_step_c4 regs m1 m DL HP HL DP n mc HC HZ Hn Hhl LDL LHP LDP HR0 CZ CE).
Qed.

Local Abbreviation L1 := (BuildTree6u_1.L1 t).

Lemma L1_step : forall DL HP HL DP n mc, 0 <= n < E ->
  L1 (V DL HP HL DP) n mc =
    if negb (arr_get FC n =? 0)
    then L1 (V DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0))) (n + 1) n
    else L1 (V (arr_set DL n (wrap16 0)) HP HL DP) (n + 1) mc.
Proof.
  intros DL HP HL DP n mc Hn. unfold BuildTree6u_1.L1.
  replace (Z.to_nat (E - n)) with (Datatypes.S (Z.to_nat (E - (n + 1)))) by lia.
  cbn [build_tree_loop1]. replace (n <? E) with true by (symmetry; apply Z.ltb_lt; lia).
  rewrite bt_Freq. destruct (arr_get FC n =? 0); cbn [negb].
  - rewrite bt_set_Len. reflexivity.
  - rewrite bt_heap_len, bt_set_heap_len. autorewrite with btupd. reflexivity.
Qed.

Lemma L1_end : forall X mc, L1 X E mc = (X, mc).
Proof. intros. unfold BuildTree6u_1.L1. replace (Z.to_nat (E - E)) with 0%nat by lia. reflexivity. Qed.

Lemma l1_loop : forall k n regs m1 m DL HP HL DP mc,
  E - n <= Z.of_nat k -> 0 <= n < E -> 0 <= HL <= n ->
  (mc = -1 /\ HL = 0 \/ 0 <= mc < n /\ 1 <= HL) ->
  arr_len DL = tsize t -> arr_len HP = 573 -> arr_len DP = 573 ->
  CI m1 m (V DL HP HL DP) -> shz0 s6a_segs m1 S dsl_SIZE -> L1REGS regs n mc ->
  exists R m' DL' HP' HL' DP' mc',
    L1 (V DL HP HL DP) n mc = (V DL' HP' HL' DP', mc')
    /\ mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_build_tree + 0x254)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrAS.f_build_tree + 0x318)) : word) m' s6a_rom)
    /\ CI m1 m' (V DL' HP' HL' DP')
    /\ L1REGS R E mc'
    /\ 0 <= HL' <= E /\ arr_len DL' = tsize t /\ arr_len HP' = 573 /\ arr_len DP' = 573
    /\ (mc' = -1 /\ HL' = 0 \/ 0 <= mc' < E /\ 1 <= HL')
    /\ (forall r : reg, reg_in r CLOB1 = false -> getr R r = getr regs r).
Proof.
  induction k as [|k IH]; intros n regs m1 m DL HP HL DP mc Hk Hn Hhl Hinv LDL LHP LDP HC HZ HR0; [lia|].
  pose proof tsize_elems as Hte.
  destruct (l1_step regs m1 m DL HP HL DP n mc HC HZ Hn Hhl LDL LHP LDP HR0) as (R1 & m2 & Hms1 & HC1 & HR1 & Hfr1).
  rewrite L1_step by lia.
  destruct (Z.eqb_spec (arr_get FC n) 0) as [CZ|CZ]; cbn [negb] in *;
    destruct (Z.eqb_spec (n + 1) E) as [CE|CE].
  - rewrite CE, L1_end. rewrite CE in HR1.
    exists R1, m2, (arr_set DL n (wrap16 0)), HP, HL, DP, mc.
    split; [reflexivity|]. split; [exact Hms1|]. split; [exact HC1|]. split; [exact HR1|].
    rewrite arr_len_set. repeat (split; [lia|]). exact Hfr1.
  - destruct (IH (n + 1) R1 m1 m2 (arr_set DL n (wrap16 0)) HP HL DP mc ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                 ltac:(rewrite arr_len_set; exact LDL) LHP LDP HC1 HZ HR1)
      as (R2 & m3 & DL' & HP' & HL' & DP' & mc' & E2 & Hms2 & HC2 & HR2 & B1 & B2 & B3 & B4 & B5 & Hfr2).
    exists R2, m3, DL', HP', HL', DP', mc'. split; [exact E2|].
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HC2|]. split; [exact HR2|].
    repeat (split; [assumption|]).
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - rewrite CE, L1_end. rewrite CE in HR1.
    exists R1, m2, DL, (arr_set HP (HL + 1) n), (HL + 1), (arr_set DP n (wrap8 0)), n.
    split; [reflexivity|]. split; [exact Hms1|]. split; [exact HC1|]. split; [exact HR1|].
    rewrite !arr_len_set. repeat (split; [lia|]). exact Hfr1.
  - destruct (IH (n + 1) R1 m1 m2 DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0)) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                 LDL ltac:(rewrite arr_len_set; exact LHP) ltac:(rewrite arr_len_set; exact LDP) HC1 HZ HR1)
      as (R2 & m3 & DL' & HP' & HL' & DP' & mc' & E2 & Hms2 & HC2 & HR2 & B1 & B2 & B3 & B4 & B5 & Hfr2).
    exists R2, m3, DL', HP', HL', DP', mc'. split; [exact E2|].
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HC2|]. split; [exact HR2|].
    repeat (split; [assumption|]).
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

End Loop1.
End Walk.
End FXG.
