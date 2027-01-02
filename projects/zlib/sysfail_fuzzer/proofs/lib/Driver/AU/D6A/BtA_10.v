(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A Require SymSplitF6a.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import BtSepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtA_5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_2.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac symex_read_hook ::= bt_read_hook.
Local Ltac symexF_acc_hook0 ::= bt_acc_hook.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp sa : Z).
Variable (t : tree_id).
Variable (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation U := (bt_upd ds t).

Hypothesis HH : BTHa F mem0 mem S p PBL ds ra sp sa RNG.

Let HLb : BRH F S p PBL := bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := bta_al _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a := bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : amem_rng (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a := bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 511 <= sa <= sp - 480 := bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a := bta_rF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

 
Variable (SPq : Z).

Local Abbreviation GB := (BtA_1.GB S sa).
Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp sa).
Local Abbreviation LOC := (BtA_1.LOC S sa t).
Local Abbreviation LOC2 := (BtA_2.LOC2 S sa t).
Local Abbreviation LOC3 := (BtA_3.LOC3 S sa t).
Local Abbreviation LOCM := (BtA_5.LOCM S sa).
Local Abbreviation QPRE := (BtA_4.QPRE S sa t SPq).
Local Abbreviation MREGS := (BtA_5.MREGS S sa t SPq).
Local Abbreviation stF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.stF t).
Local Abbreviation FB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.FB.
Local Abbreviation tsize_elems := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.elems_range t).
Local Abbreviation toff_mod4 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.toff_mod4 t).

Lemma ci_shz2 : forall m1 m X, CI m1 m X -> shz0 s6a_segs m1 S dsl_SIZE -> shz0 s6a_segs m S dsl_SIZE.
Proof using HH RNG ds mem ra. exact (BtA_1.ci_shz F mem0 mem S p PBL ds ra sp sa RNG HH). Qed.
Lemma LOC_keep2 : forall m1 m Fv FBa, agree_out GB m1 m -> LOC m1 Fv FBa -> LOC m Fv FBa.
Proof using F HH PBL RNG ds mem mem0 p ra sp. exact (BtA_1.LOC_keep F mem0 mem S p PBL ds ra sp sa t RNG HH). Qed.
Lemma HRSd2 : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using F HH HLb PBL ds mem mem0 p ra sa sp. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply bt_shz_rng_div; [lia | lia | exact (bta_rSs _ _ _ _ _ _ _ _ _ _ _ HH)]. Qed.

 
Local Ltac open_ci HC HZ :=
  let HSZ := fresh "HSZ" in pose proof (ci_shz2 _ _ _ HC HZ) as HSZ; unfold dsl_SIZE in HSZ;
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold mapped, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in MF;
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
  let HFf := fresh "HFf" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in let Hsp' := fresh "Hsp'" in
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a, dsl_SIZE in Hsp', HFf, HfS, HfP;
  let APS := fresh "AP_SP" in assert (APS : apz S 5968 PB PBL) by (unfold apz; lia);
  let APF := fresh "AP_FS" in assert (APF : apz (sp - 4608) 4608 S 5968) by (unfold apz; lia);
  let APP := fresh "AP_FP" in assert (APP : apz (sp - 4608) 4608 PB PBL) by (unfold apz; lia);
  clear HD HfS HfP;
  let BS := fresh "BS" in
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (pose proof HAS as X; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X; lia);
  let BF := fresh "BF" in
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47) by (pose proof HAF as X; unfold amem_rng, SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in X; lia);
  let HAS5 := fresh "HAS5" in assert (HAS5 : amem_rng S 5968) by exact HAS;
  let HAS5' := fresh "HAS5'" in assert (HAS5' : amem_rng S 5968) by exact HAS;
  let HAF5 := fresh "HAF5" in assert (HAF5 : amem_rng (sp - 4608) 4608) by exact HAF;
  let HRS5 := fresh "HRS5" in assert (HRS5 : rng RNG S 5968) by exact HRS;
  let HRF5 := fresh "HRF5" in assert (HRF5 : rng RNG (sp - 4608) 4608) by exact HRF;
  let HRSd := fresh "HRSd" in pose proof HRSd2 as HRSd;
  let HS8' := fresh "HS8'" in pose proof HS8 as HS8';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Htm := fresh "Htm" in pose proof toff_mod4 as Htm;
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa'.

Local Ltac run C vb fuel dirs rds pins pv FC DL HP DP BC := bt_run C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.


Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => bt_side_closer
  end.


Local Ltac k_zb v := lazymatch v with ?u + _ => k_zb u | ?u - _ => k_zb u | _ => v end.
Local Ltac k_one := first [ (vm_compute; discriminate) | lia ].
Local Ltac k_acc :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in ?R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?A, _) =>
      lazymatch A with
      | ?X / 2 ^ 3 + _ =>
          let bX := k_zb X in
          match goal with
          | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng R (?P / 2 ^ 3 + _) ((?P + ?L - 1) / 2 ^ 3 - ?P / 2 ^ 3 + 1) |- _ =>
              let bP := k_zb P in constr_eq bP bX;
              eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | k_one | ];
              let HX := fresh "HX" in assert (HX : P <= X /\ X < P + L) by (split; lia);
              clear - HX; Z.div_mod_to_equations; lia
          | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng R (?P / 2 ^ 3 + _) ?len |- _ =>
              let bP := k_zb P in constr_eq bP bX;
              match goal with HM : P mod _ = 0 |- _ =>
                eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | k_one | ];
                let HX := fresh "HX" in assert (HX : P <= X /\ X < P + 8 * len) by (split; lia);
                clear - HX HM; Z.div_mod_to_equations; lia
              end
          end
      | _ =>
          let bA := k_zb A in
          match goal with
          | H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng R ?lo _ |- _ =>
              let bl := k_zb lo in constr_eq bl bA;
              eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | k_one | split; lia]
          end
      end
  end.
Local Ltac k_mod8 :=
  first [ assumption
        | lazymatch goal with |- ?b mod 8 = 0 =>
            match goal with H : b mod 32 = 0 |- _ => clear - H; Z.div_mod_to_equations; lia end end ].
Local Ltac k_sep_shsh :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + ?c1 <= ?b / 2 ^ 3 + _ \/ ?b / 2 ^ 3 + ?c3 <= ?x / 2 ^ 3 + ?c2 =>
      let bx := k_zb x in
      match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz ?a _ ?b' _ |- _ =>
        constr_eq b' b; let ba := k_zb a in constr_eq ba bx;
        let HH := fresh "HH" in
        assert (HH : x / 2 ^ 3 + c1 <= b / 2 ^ 3 + c2 \/ b / 2 ^ 3 + c3 <= x / 2 ^ 3 + c2)
          by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.shsh_sep _ _ _ _ _ _ _ _ H);
              [slin | k_mod8 | slin | reflexivity | reflexivity]);
        clear - HH; lia
      end
  end.
Local Ltac k_sep := first [ sep_fast | k_sep_shsh ].
Local Ltac k_kit :=
  lazymatch goal with
  | |- _ \/ _ => k_sep
  | |- forall _, _ => intros; bt_nf; first [apply pb_range | apply hv_range | apply wb_range]
  | |- 0 <= _ / 2 ^ 3 + _ /\ _ => sh_top
  | |- (_ /\ _) /\ _ /\ _ => split; [split; blia | split; [lia | sto_fast]]
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in _ _ => cbv beta iota; symex_cbn; bt_nf; bt_vfix; k_acc
  end.
Local Ltac go_k := solve [unfold SymSplitF6a.symF_todo; k_kit].
Local Ltac go_o := SymSplitF6a.symF_go; scm.
 
Local Ltac go_s :=
  lazymatch goal with
  | |- SymSplitF6a.symF_todo ?k ?G =>
      change G;
      lazymatch k with
      | 5%nat => cbv beta iota; symex_cbn
      | 4%nat => try (split; [lia|]); try (split; [lia|])
      | _ => idtac
      end
  end.


Local Ltac k_oth HFf :=
  rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges _ _ _ =>
      first [ solve [eapply sub_franges_mono; [exact HFf | lia | lia]] | bt_oth HFf ]
  | |- _ \/ _ => first [ solve [sep_apz] | bt_oth HFf ]
  | |- _ => bt_oth HFf
  end.
Local Ltac k_rod_tower HRC MS MP MF :=
  apply (trees_rod_clearA_wr _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              lazymatch type of Hx with
              | context [sa] => first [apply MF; lia | apply MS; lia | apply MP; lia]
              | _ => first [apply MS; lia | apply MP; lia | apply MF; lia]
              end
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
Local Ltac bt_run_open C vb fuel dirs rds pins pv stf RNG :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    SymSplitF6a.symF_open s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals stf F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_open C vb fuel dirs rds pins pv FC DL HP DP BC := bt_run_open C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.


Local Ltac is_keepZ T :=
  lazymatch T with
  | ?A /\ ?B => is_keepZ A; is_keepZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz _ _ _ _ => idtac
  end.
Local Ltac keepZ :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_keepZ T then fail else clear H
         end.


Local Ltac bt_acc_hook_k :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG _ _ |- _ =>
            eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
            [reflexivity | keepZ; lia
            | keepZ; repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end; Z.div_mod_to_equations; lia ] end
      | _ => match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG _ _ |- _ =>
               eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
               [reflexivity | keepZ; lia | keepZ; lia] end
      end
  end.
Local Ltac bt_acc_hook_kf := first [ bt_acc_hook_k | bt_acc_hook ].
Local Ltac symexF_acc_hook0 ::= bt_acc_hook_kf.


Local Ltac bt2_zbase v := lazymatch v with ?u + _ => bt2_zbase u | ?u - _ => bt2_zbase u | _ => v end.
Local Ltac is_keepZr3 T :=
  lazymatch T with
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng _ _ _ => idtac
  | _ => is_keepZ T
  end.
Local Ltac keepZr3 :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_keepZr3 T then fail else clear H
         end.
Local Ltac bt2_div := repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end; Z.div_mod_to_equations; lia.
Local Ltac bt_acc_hook_k3 :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ?A, _) =>
      keepZr3;
      lazymatch A with
      | context [?X / 2 ^ 3] =>
          first [ match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (?Y / 2 ^ 3 + _) _ |- _ =>
                    lazymatch X with context [Y] =>
                      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
                      [reflexivity | lia | bt2_div] end end
                | match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG _ _ |- _ =>
                    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
                    [reflexivity | lia | bt2_div] end ]
      | _ =>
          let bA := bt2_zbase A in
          first [ match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG ?lo _ |- _ =>
                    let bl := bt2_zbase lo in constr_eq bl bA;
                    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
                    [reflexivity | lia | lia] end
                | match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG _ _ |- _ =>
                    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H);
                    [reflexivity | lia | lia] end ]
      end
  end.
Local Ltac bt_acc_hook_k3f := first [ bt_acc_hook_k3 | bt_acc_hook_kf ].
Local Ltac symexF_acc_hook0 ::= bt_acc_hook_k3f.


Local Ltac is_keepZc T :=
  lazymatch T with
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell _ _ _ _ _ => idtac
  | _ => is_keepZ T
  end.
Local Ltac keepZc :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_keepZc T then fail else clear H
         end.

 
Lemma spill_keep2 : forall m1 m a v, agree_out GB m1 m -> sa <= a -> a + 8 <= sa + 376 ->
  cell s6a_segs m1 a 8 v -> cell s6a_segs m a 8 v.
Proof using F HH PBL RNG ds mem mem0 p ra sp. intros m1 m a v HAG H1 H2 HC. eapply BtA_1.spill_keep; eassumption. Qed.

Lemma LOC2_keep : forall m1 m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out GB m1 m -> LOC2 m1 -> LOC2 m.
Proof using F HH Hsa PBL RNG ds mem mem0 p ra sp.
  intros m1 m HAG (C1 & C2). pose proof Hsa as Hsa'.
  split; (eapply spill_keep2; [exact HAG | lia | lia | eassumption]).
Qed.

Lemma LOCM_keep2 : forall m1 m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out GB m1 m -> LOCM m1 -> LOCM m.
Proof using F HH Hsa PBL RNG ds mem mem0 p ra sp.
  intros m1 m HAG (C1 & C2). pose proof Hsa as Hsa'.
  split; (eapply spill_keep2; [exact HAG | lia | lia | eassumption]).
Qed.

Lemma LOC3_keep : forall m1 m FBa, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out GB m1 m -> LOC3 m1 FBa -> LOC3 m FBa.
Proof using F HH Hsa PBL RNG ds mem mem0 p ra sp.
  intros m1 m FBa HAG (C1 & C2 & C3). pose proof Hsa as Hsa'.
  repeat split; (eapply spill_keep2; [exact HAG | lia | lia | eassumption]).
Qed.

 
Lemma AGW_am : Forall (fun r => amem_rng (fst r) (snd r)) [(S, dsl_SIZE); (sa, 376)].
Proof using F HAF HAS HH Hsa PBL RNG ds mem mem0 p ra sp.
  pose proof HAS as X1. pose proof HAF as X2. pose proof Hsa as X3.
  unfold amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a, dsl_SIZE in *.
  repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
Qed.

 
Local Ltac ag_spill :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  apply agree_out_refl.

 
Local Ltac cell_past :=
  repeat (first [ apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                    first [lia | bt_apz_lia] ] ]); assumption.

 
Local Ltac wrote_val :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia;
  first [ reflexivity | f_equal; lia
        | lazymatch goal with
          | |- Z_to_le_bytes 8 (Z.lxor ?x (-1)) = _ =>
              rewrite <- (Z_to_le_bytes_mod64 8 (Z.lxor x (-1))) by lia; rewrite lxor_m1_mod64 by lia; f_equal; lia
          end
        | rewrite lxor_m1_mod64 by lia; f_equal; lia ].

 
Local Ltac cell_wrote :=
  repeat (first [ lazymatch goal with
                  | |- cell _ (wbytes _ (zw ?b) _) ?a _ _ =>
                      constr_eq a b; apply cell_write_same_eqmA; [reflexivity | lia | cbn; lia | wrote_val ]
                  end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                    first [lia | bt_apz_lia] ] ]).

 
Local Ltac spill_fin m0 Hms HB HRC MS MP MF HFf ks :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M ks ltac:(k_oth HFf);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ first [ exact HB2 | eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity ]
                          | split; [ k_rod_tower HRC MS MP MF
                                   | split; [ apply agree_out_refl
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ] |];
          let AGM := fresh "AGM" in
          assert (AGM : agree_out [(S, dsl_SIZE); (sa, 376)] m0 M) by ag_spill
      end
  end.

Local Ltac shz_fin AGM HSZ :=
  apply (shz0_agree s6a_segs _ _ _ S dsl_SIZE AGM); [| unfold dsl_SIZE; exact HSZ];
  apply shadow_disj_list; [exact AGW_am | exact HAS | unfold dsl_SIZE; lia].

 


Definition LOCP (m : word -> option byte) (mc : Z) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 168) 8 mc /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 208) 8 (S + 2976).

Lemma LOCP_keep : forall m1 m mc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out GB m1 m -> LOCP m1 mc -> LOCP m mc.
Proof using F HH Hsa PBL RNG ds mem mem0 p ra sp.
  intros m1 m mc HAG (C1 & C2). pose proof Hsa as Hsa'.
  split; (eapply spill_keep2; [exact HAG | lia | lia | eassumption]).
Qed.

Definition MH : Z := (addr! (AddrAUS.f_build_tree + 0x708)).
Definition btCm : cfg := CFG FB [] [EVar 1%nat] [MH] [].
 
Definition VBm : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 2 ^ 63); (37%nat, 600)].
Definition MPM : list (Z * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.expr) :=
  [(23, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37); (9, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36); (21, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2976)); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2047));
   (25, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 4); (1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33); (27, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880)].
Definition CLOBM : list reg := [10; 11; 12; 13; 14; 15; 18; 19; 20; 21; 22; 24; 25; 26]%bv.

Lemma m_proA : forall regs m1 m FC DL HP hl HM DP BC OL SL MC Fv FBa mc,
  CI m1 m (U FC DL HP hl HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa -> LOC2 m1 ->
  LOC3 m1 FBa ->
  0 <= hl < 600 -> 0 <= mc < 600 ->
  QPRE regs 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw mc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 2047) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 2976)
  -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 4 ->
  exists R m',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x678)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x708)) : word) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ CI m' m' (U FC DL HP hl HM DP BC OL SL MC) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE
    /\ LOC m' Fv FBa /\ LOC2 m' /\ LOC3 m' FBa /\ LOCM m' /\ LOCP m' mc
    /\ MREGS R hl E
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE); (sa, 376)] m m'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r CLOBM = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HAF HAS HH HLb HRF HRS HS8 Hcf Hsa Htt mem ra.
  intros regs m1 m FC DL HP hl HM DP BC OL SL MC Fv FBa mc HC HZ HL0 HL2 HL3 Hhl Hmc HR0 P23 P20 P21 P27 P25.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0)
    as (C176 & C184 & C216 & C224 & C232 & C240 & C248 & C256 & C264 & C272 & C280 & C312 & C320 & C336 & C344 & C368).
  pose proof (LOC2_keep m1 m HAG0 HL2) as (C304 & C288).
  pose proof (LOC3_keep m1 m FBa HAG0 HL3) as (D192 & D160 & D200).
  clear HAG0.
  open_ci HC HZ.
  destruct HR0 as (P10 & P19 & P22 & P1 & P9 & P2).
  assert (BSH : 0 <= (S + 5300) / 2 ^ 3 + 2147450880 < 2 ^ 63) by (clear - BS; Z.div_mod_to_equations; lia).
  run_open btCm VBm 45%nat [true]
      [RVal (EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 32) (ELit 5300)); RVal (EVar 34); RVal (EVar 35);
       RVal (EAdd (EVar 32) (ELit 5304)); RVal (EVar 32)]
      MPM [S; T; hl; E; sa; mc] FC DL HP DP BC.
  6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
  58-60: go_o.
  55-57: go_o.
  53-54: go_o.
  52: go_k.
  50-51: go_o.
  49: go_k.
  47-48: go_o.
  41-46: go_k.
  40: go_k.
  39: go_o.
  38: go_k.
  37: go_o.
  36: go_k.
  35: go_o.
  30-34: go_k.
  3-29: go_o.
  1-2: go_o.
  assert (AP_aS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz sa 376 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE)
    by (pose proof AP_FS as K5X; pose proof Hsa' as K5Y; clear - K5X K5Y; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in *; lia).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in AP_aS.
  assert (AP_aP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz sa 376 PB PBL)
    by (pose proof AP_FP as K5X; pose proof Hsa' as K5Y; clear - K5X K5Y; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz in *; lia).
  spill_fin m Hms HB HRC MS MP MF HFf [KOther; KOther; KOther; KOther; KOther; KOther; KOther].
  split; [shz_fin AGM HSZ|].
  split.
  { unfold BtA_1.LOC; repeat split.
    16: (solve [keepZc; cell_past]).
    15: (solve [keepZc; cell_past]).
    14: (solve [keepZc; cell_past]).
    13: (solve [keepZc; cell_past]).
    12: (solve [keepZc; cell_past]).
    11: (solve [keepZc; cell_past]).
    10: (solve [keepZc; cell_past]).
    9: (solve [keepZc; cell_past]).
    8: (solve [keepZc; cell_past]).
    7: (solve [keepZc; cell_past]).
    6: (solve [keepZc; cell_past]).
    5: (solve [keepZc; cell_past]).
    4: (solve [keepZc; cell_past]).
    3: (solve [keepZc; cell_past]).
    2: (solve [keepZc; cell_past]).
    1: (solve [keepZc; cell_past]). }
  split.
  { unfold BtA_2.LOC2; repeat split.
    2: (solve [keepZc; cell_past]).
    1: (solve [keepZc; cell_past]). }
  split.
  { unfold BtA_3.LOC3; repeat split.
    3: (solve [keepZc; cell_past]).
    2: (solve [keepZc; cell_past]).
    1: (solve [keepZc; cell_past]). }
  split; [unfold BtA_5.LOCM; repeat split; solve [cell_wrote]|].
  split; [unfold LOCP; repeat split; solve [cell_wrote]|].
  split; [unfold BtA_5.MREGS; bt_regs_of HR Hfr|].
  split; [exact AGM | bt_fr_weak Hfr].
Qed.

 
Definition G1 : Z := (addr! (AddrAUS.f_build_tree + 0xbd4)).
Definition btCg1 : cfg := CFG FB [] [EVar 1%nat] [G1] [].
 
Definition VBg1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 2 ^ 63)].
Definition GP1 : list (Z * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.expr) :=
  [(24, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 3012)) 3) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880)); (9, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36);
   (18, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 3012)); (10, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 5304)); (20, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 3008));
   (27, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880)].

 
Definition G1REGS (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sa /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 3008) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw SPq.
Definition CLOBG1 : list reg := [10; 11; 12; 13]%bv.

Lemma g1A : forall regs m1 m FC DL HP HM DP BC OL SL MC Fv FBa node,
  CI m1 m (U FC DL HP 1 HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa -> LOCM m1 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len HP = 573 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get HP 1 < 573 -> 2 <= HM <= 571 -> 0 <= node < 600 ->
  MREGS regs 1 node -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 5304) ->
  exists R m',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0xb64)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0xbd4)) : word) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (U FC DL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_set HP (HM - 1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get HP 1)) 1 (HM - 1) DP BC OL SL MC)
    /\ G1REGS R
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r CLOBG1 = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HAF HAS HFS HH HLb HRF HRS HS8 Hcf Hsa Htt mem ra.
  intros regs m1 m FC DL HP HM DP BC OL SL MC Fv FBa node HC HZ HL0 HLM HLh Hh1 Hhm Hnode HR0 P10.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0)
    as (C176 & C184 & C216 & C224 & C232 & C240 & C248 & C256 & C264 & C272 & C280 & C312 & C320 & C336 & C344 & C368).
  pose proof (LOCM_keep2 m1 m HAG0 HLM) as (C328 & C296).
  clear HAG0.
  open_ci HC HZ.
  destruct HR0 as (P14 & P22 & P26 & P19 & P25 & P18 & P24 & P27 & P20 & P21 & P15 & P1 & P9 & P2).
  assert (V1 : hv HP 1 = arr_get HP 1) by (apply hv_get; lia).
  assert (BSH : 0 <= (S + 5304) / 2 ^ 3 + 2147450880 < 2 ^ 63) by (clear - BS; Z.div_mod_to_equations; lia).
  

  assert (E32 : szwrap 32 (HM + -1) = HM + -1) by (apply szwrap32_small; lia).
  run_open btCg1 VBg1 35%nat [false; false; true; false; true; true; false]
      [RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32) (ELit 5304)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EApp1 2 (ELit 1)); RVal (EVar 34);
       RVal (ESub (ELit 18446744073709551615) (EAdd (EVar 32) (ELit 3008))); RVal (ELit 0)]
      GP1 [S; T; HM; node; sa] FC DL HP DP BC.
  6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
  58: go_k.
  56-57: go_o.
  54-55: go_k.
  53: go_o.
  50-52: go_k.
  49: go_o.
  46-48: go_k.
  43-45: go_o.
  42: go_k.
  41: go_o.
  39-40: go_k.
  38: go_o.
  33-37: go_k.
  16-32: go_o.
  14-15: go_s.
  6-13: go_o.
  1-5: go_o.
  all: (try rewrite !E32 in *;
    try rewrite !(Z.mod_small (S + (HM + -1) * 2 ^ 2 + 3008) (2 ^ 64)) in * by lia;
    lazymatch goal with
    | _ : regs_ok _ _ _ |- _ => idtac
    | |- _ => bt_side_closer
    end).
  bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KHm; KHeap (HM - 1)]
    ltac:(split; [unfold G1REGS; bt_regs_of HR Hfr | bt_fr_weak Hfr]);
    (cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.stF]; rewrite V1; reflexivity).
Qed.

 


Local Abbreviation dsc_off_val := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.dsc_off_val t).



Definition LOCG (m : word -> option byte) (Fv FBa mc : Z) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 176) 8 Fv /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 184) 8 (FBa / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 216) 8 ((S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BuildTreeLib.dsc_off t) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 224) 8 ((S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BuildTreeLib.dsc_off t + 16) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 232) 8 (S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BuildTreeLib.dsc_off t + 16) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 240) 8 FBa
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 248) 8 (S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BuildTreeLib.dsc_off t) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 256) 8 0
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 264) 8 E /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 272) 8 (2 ^ 64 - 1 - T)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 312) 8 (S + 5304) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 320) 8 (S + 5300)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 344) 8 ((S + 5304) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 368) 8 FBa
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 336) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.TreesRod.STP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesRod6a.R6a t) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 280) 8 ((S + 2976) / 2 ^ 3 + 2147450880)
  /\ LOC2 m /\ LOC3 m FBa /\ LOCM m /\ LOCP m mc.

 
Local Ltac open_desc HB HRC MS MF :=
  let Cdyn := fresh "Cdyn" in let Csd := fresh "Csd" in
  destruct (BRT_desc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as (Cdyn & Csd);
  replace (match t with TL => AddrAUS.d_static_l_desc | TD => AddrAUS.d_static_d_desc | TB => AddrAUS.d_static_bl_desc end)
    with (SDAa t) in Csd by (destruct t; reflexivity);
  let Cst := fresh "Cst" in let Cex := fresh "Cex" in let Cbase := fresh "Cbase" in let Celems := fresh "Celems" in
  let Cml := fresh "Cml" in
  destruct (sdescA_cells s6a_segs _ trodA_ok6a HRC t) as (Cst & Cex & Cbase & Celems & Cml);
  let RODS := fresh "RODS" in
  pose proof (mapped_rodA_apart s6a_segs _ S 5968 trodA_ok6a HRC MS ltac:(lia) ltac:(lia)) as RODS;
  let RODF := fresh "RODF" in
  pose proof (mapped_rodA_apart s6a_segs _ (sp - 4608) 4608 trodA_ok6a HRC MF ltac:(lia) ltac:(lia)) as RODF;
  unfold SDL_A in RODS, RODF;
  let HSDA := fresh "HSDA" in
  assert (HSDA : AddrAUS.d_static_l_desc <= SDAa t /\ SDAa t + 32 <= (AddrAUS.d_static_bl_desc + 0x20)) by (destruct t; cbn; unfold SDL_A, SDD_A, SDB_A; lia);
  let HAD := fresh "HAD" in assert (HAD : amem_rng (SDAa t) 32) by (unfold amem_rng, SHB; lia);
  let HSTP := fresh "HSTP" in assert (HSTP : 0 <= STP R6a t < 2 ^ 32) by (destruct t; cbn; lia);
  let HEXP := fresh "HEXP" in assert (HEXP : 0 <= EXP R6a t < 2 ^ 32) by (destruct t; cbn; lia);
  let ASD := fresh "AP_SD" in
  assert (ASD : apz S 5968 AddrAUS.d_static_l_desc 160) by (unfold apz; destruct RODS as [_ X]; lia);
  let AFD := fresh "AP_FD" in
  assert (AFD : apz (sp - 4608) 4608 AddrAUS.d_static_l_desc 160) by (unfold apz; destruct RODF as [_ X]; lia);
  clear RODS RODF.

Definition G3 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0xcb0)).
Definition btCg3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 1%nat] [G3] [].


Definition VBg3 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 32); (37%nat, 2 ^ 32);
   (38%nat, 2 ^ 32); (39%nat, 300); (40%nat, 16); (41%nat, 600)].



Definition G3REGS (R : bvmap 5 word) (MC : Z) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.TreesRod.EXP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesRod6a.R6a t) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 14 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.sd_max_length t) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.sd_extra_base t)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw T /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw MC /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 2976) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 5304)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sa /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 3008) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw SPq.
Definition CLOBG3 : list reg := [5; 10; 11; 12; 13; 14; 15; 21; 24; 25]%bv.

Lemma g3A : forall regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa,
  CI m1 m (U FC DL HP HL HM DP BC OL SL MC) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE ->
  LOC m1 Fv FBa -> LOC2 m1 -> LOC3 m1 FBa -> LOCM m1 -> LOCP m1 MC ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesRodA6a.SDAa t) 32 -> 0 <= MC < 573 ->
   
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (AddrAUS.d_static_l_desc / 2 ^ 3 + 2147450880) 25 ->
  G1REGS regs ->
  exists R m',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0xbd4)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0xcb0)) : word) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ CI m' m' (U FC DL HP HL HM DP BC OL SL MC) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m' S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE
    /\ LOCG m' Fv FBa MC
    /\ G3REGS R MC
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE); (sa, 376)] m m'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r CLOBG3 = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).


Proof using fx F mem0 mem S p PBL ds ra sp sa t RNG HH SPq.
  intros regs m1 m FC DL HP HL HM DP BC OL SL MC Fv FBa HC HZ HL0 HL2 HL3 HLM HLP HSD Hmc HRDs HR0.
  pose proof (bta_rI _ _ _ _ _ _ _ _ _ _ _ HH) as HRI.
  pose proof HC as (_ & _ & HAG0 & _).
  pose proof (LOC_keep2 m1 m Fv FBa HAG0 HL0)
    as (C176 & C184 & C216 & C224 & C232 & C240 & C248 & C256 & C264 & C272 & C280 & C312 & C320 & C336 & C344 & C368).
  pose proof (LOC2_keep m1 m HAG0 HL2) as (C304 & C288).
  pose proof (LOC3_keep m1 m FBa HAG0 HL3) as (D192 & D160 & D200).
  pose proof (LOCM_keep2 m1 m HAG0 HLM) as (C328 & C296).
  pose proof (LOCP_keep m1 m MC HAG0 HLP) as (C168 & C208).
  clear HAG0.
  open_ci HC HZ.
  open_desc HB HRC MS MF.
  pose proof dsc_off_val as (Hdo & Hdo8).
  assert (Hml : 7 <= sd_max_length t <= 15) by (destruct t; cbn; unfold MAX_BITS, MAX_BL_BITS; lia).
  assert (Hbase : 0 <= sd_extra_base t < 300)
    by (destruct t; cbn; unfold LITERALS, L_CODES, LENGTH_CODES in *; lia).
  destruct HR0 as (P9 & P27 & P20 & P2).
  assert (BD0 : 0 <= (S + dsc_off t) / 2 ^ 3 + 2147450880 < 2 ^ 64)
    by (pose proof BS as X1; pose proof Hdo as X2; clear - X1 X2; Z.div_mod_to_equations; lia).
  assert (BD8 : 0 <= (S + dsc_off t + 8) / 2 ^ 3 + 2147450880 < 2 ^ 64)
    by (pose proof BS as X1; pose proof Hdo as X2; clear - X1 X2; Z.div_mod_to_equations; lia).
  assert (BD16 : 0 <= (S + dsc_off t + 16) / 2 ^ 3 + 2147450880 < 2 ^ 64)
    by (pose proof BS as X1; pose proof Hdo as X2; clear - X1 X2; Z.div_mod_to_equations; lia).
  assert (BBL : 0 <= (S + 2976) / 2 ^ 3 + 2147450880 < 2 ^ 63) by (clear - BS; Z.div_mod_to_equations; lia).
   
  assert (USD8 : SDAa t mod 8 = 0) by (destruct t; reflexivity).
  run_open btCg3 VBg3 70%nat [true; false; true; true; true; true; true; false; false; false]
      [RVal (EAdd (EShr (EVar 35) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 32) (ELit 5304)); RVal (EAdd (EVar 32) (ELit 2976));
       RVal (EAdd (EShr (EAdd (EVar 35) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EVar 35); RVal (EVar 33); RVal (EAdd (EVar 35) (ELit 8));
       RVal (EAdd (EShr (EAdd (EVar 35) (ELit 16)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EAdd (EVar 35) (ELit 16)); RVal (EVar 36); RVal (ELit 0); RVal (ELit 0); RVal (EVar 41);
       RVal (ELit 0); RVal (EVar 37); RVal (EVar 38); RVal (ELit 0); RVal (EVar 39); RVal (ELit 0);
       RVal (EVar 40)]
      [(9, EVar 34); (27, ELit 2147450880)]
      [S; T; sa; S + dsc_off t; SDAa t; STP R6a t; EXP R6a t; sd_extra_base t; sd_max_length t; MC]
      FC DL HP DP BC.
  6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb. 3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
  103: go_o.
  102: go_k.
  101: go_o.
  100: go_o.
  99: go_o.
  98: go_o.
  97: go_o.
  96: go_o.
  95: go_o.
  94: go_k.
  93: go_o.
  92: go_o.
  91: go_k.
  90: go_o.
  89: go_k.
  88: go_o.
  87: go_o.
  86: go_k.
  85: go_o.
  84: go_k.
  83: go_o.
  82: go_o.
  81: go_o.
  80: go_k.
  79: go_o.
  78: go_k.
  75-77: go_k.
  74: go_o.
  70-73: go_k.
  69: go_o.
  67-68: go_k.
  66: go_o.
  65: go_k.
  64: go_o.
  59-63: go_k.
  34-58: go_o.
  33: go_o.
  30-32: go_o.
  29: go_o.
  22-28: go_o.
  4-21: go_o.
  1-3: go_o.
  assert (AP_aS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz sa 376 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE)
    by (pose proof AP_FS as K5X; pose proof Hsa' as K5Y; clear - K5X K5Y; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in *; lia).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE in AP_aS.
  assert (AP_aP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz sa 376 PB PBL)
    by (pose proof AP_FP as K5X; pose proof Hsa' as K5Y; clear - K5X K5Y; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.BtA_1.apz in *; lia).
  spill_fin m Hms HB HRC MS MP MF HFf [KOther; KOther].
  split; [shz_fin AGM HSZ|].
  split.
  { unfold LOCG; repeat split.
    25: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    24: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    23: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    22: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    21: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    20: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    19: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    18: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    17: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    16: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    15: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    14: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    13: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    12: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    11: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    10: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    9: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    8: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    7: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    6: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    5: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    4: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    3: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    2: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]).
    1: (solve [keepZc; first [ solve [cell_past] | solve [cell_wrote] ]]). }
  split; [unfold G3REGS; bt_regs_of HR Hfr|].
  split; [exact AGM | bt_fr_weak Hfr].
Qed.

End Walk.
End FXG.
