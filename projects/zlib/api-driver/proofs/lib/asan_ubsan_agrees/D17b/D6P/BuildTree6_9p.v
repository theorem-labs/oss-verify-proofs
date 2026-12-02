(*                   (zlib 1.4): the P twin of flush's 1.4                  (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import GenCodesModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import BuildTree6_1p BuildTree6_2p BuildTree6_6p BuildTree6_7p BuildTree6_8p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variable (t : tree_id).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation SP := (sp - 144).
Local Abbreviation BRm := (BR6p F mem0 S p PBL).
Local Abbreviation U := (bt_upd ds t).
Local Abbreviation SDA := (SDA R6p).
Local Abbreviation STP := (STP R6p).
Local Abbreviation EXP := (EXP R6p).

Hypothesis HH : BTH F mem0 mem S p PBL ds ra sp.

Let Hret : ret_ok ra := bth_ret _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := bth_L _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bth_FS _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp 144 := bth_fr _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := bth_br _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6p mem := bth_rod _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 144 <= sp <= 2 ^ 63 := proj1 Hcf.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Abbreviation GB := (BuildTree6_1p.GB S sp).
Local Abbreviation CI := (BuildTree6_1p.CI F mem0 S p PBL sp).
Local Abbreviation FRM := (BuildTree6_1p.FRM sp).
Local Abbreviation stree_dl := (BuildTree6_1p.stree_dl t).
Local Abbreviation stF := (BuildTree6_1p.stF t).
Local Abbreviation L1REGS := (BuildTree6_1p.L1REGS S sp t).
Local Abbreviation X0 := (BuildTree6_1p.X0 ds t).
Local Abbreviation L1 := (BuildTree6_1p.L1 t).
Local Abbreviation tsize_elems := (BuildTree6_1p.tsize_elems t).
Local Abbreviation elems_range := (BuildTree6_1p.elems_range t).
Local Abbreviation dsc_off_val := (BuildTree6_1p.dsc_off_val t).
Local Abbreviation SDA_range := (BuildTree6_1p.SDA_range t).
Local Abbreviation STP_range := (BuildTree6_1p.STP_range t).
Local Abbreviation EXP_range := (BuildTree6_1p.EXP_range t).


Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [BuildTree6_1p.stF].

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ].

(* [comment removed for export] *)
Local Ltac run_with C vb fuel dirs rds pins pv FC DL HP DP BC :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs C fuel dirs rdv pinsv vbv NoRegions pv NoVals ((BuildTree6_1p.stF t) FC DL HP DP BC) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* [comment removed for export] *)
Local Ltac open_ci_gen thin HC :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold mapped in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C := fresh "C" in
  pose proof (BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as C;
  let CFC := fresh "CFC" in let CDL := fresh "CDL" in let CHP := fresh "CHP" in let CDP := fresh "CDP" in let CBC := fresh "CBC" in
  let Chl := fresh "Chl" in let Chm := fresh "Chm" in let Copt := fresh "Copt" in let Cstat := fresh "Cstat" in let Cmc := fresh "Cmc" in
  destruct C as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc);
  let Cdyn := fresh "Cdyn" in let Csd := fresh "Csd" in
  destruct (BRT_desc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as (Cdyn & Csd);
  replace (match t with TL => AddrP.d_static_l_desc | TD => AddrP.d_static_d_desc | TB => AddrP.d_static_bl_desc end) with (SDA t) in Csd by (destruct t; reflexivity);
  let Cst := fresh "Cst" in let Cex := fresh "Cex" in let Cbase := fresh "Cbase" in let Celems := fresh "Celems" in let Cml := fresh "Cml" in
  destruct (sdesc_cells R6p _ _ trod_ok6p HRC t) as (Cst & Cex & Cbase & Celems & Cml);
  clear Hsc Har;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hdo := fresh "Hdo" in pose proof dsc_off_val as Hdo;
  let Hsda := fresh "Hsda" in pose proof SDA_range as Hsda;
  let Hstp := fresh "Hstp" in pose proof STP_range as Hstp;
  let RODS := fresh "RODS" in
  pose proof (mapped_rod_apart R6p _ _ S 5968 trod_ok6p HRC MS ltac:(lia) ltac:(lia)) as RODS;
  let RODF := fresh "RODF" in
  pose proof (mapped_rod_apart R6p _ _ (sp - 144) 144 trod_ok6p HRC MF ltac:(lia) ltac:(lia)) as RODF;
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODF;
  (* [comment removed for export] *)
  lazymatch thin with
  | true => clear RODS RODF HD Cst Cex Cbase Celems Cml Cdyn Csd; try clear HPB'
  | false => idtac
  end.
Local Ltac open_ci HC := open_ci_gen false HC.
Local Ltac open_ciT HC := open_ci_gen true HC.


(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold BuildTree6_1p.GB;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

(* [comment removed for export] *)
Local Ltac rod_tower HRC MS MP MF :=
  apply (trees_rod_clear_wr R6p _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              first [apply MS; lia | apply MP; lia | apply MF; lia]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.

(* [comment removed for export] *)
Local Ltac oth HFf :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold dsl_SIZE in *; lia | eapply sub_franges_mono; [exact HFf | lia | lia] ].

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [assumption | reflexivity | f_equal; lia | f_equal; f_equal; lia | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption ] end ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
Local Ltac blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf ks tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M ks ltac:(oth HFf);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity
                          | split; [ rod_tower HRC MS MP MF
                                   | split; [ ag_tower HAG
                                            | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                              repeat (apply wbytes_grows); apply MF; exact Hx ] ] ]
                 | tregs ]
      end
  end.


(* [comment removed for export] *)
Lemma pb_read2 : forall m P n (a0 : arr) i a,
  cells DPImg.psegs m P 2 2 n (arr_get a0) -> 0 <= i < n -> 0 <= arr_get a0 i < 65536 -> a = P + 2 * i ->
  exists bs, rdn DPImg.psegs m (zw a) 2 = Some bs /\ bytes_le_to_Z bs = pb a0 i.
Proof using .
  intros m P n a0 i a Hc Hi Hr ->. unfold pb. rewrite Z.mod_small by exact Hr.
  apply (cells_read_small DPImg.psegs m P 2 2 n (arr_get a0) i Hc Hi). cbn. lia.
Qed.

(* [comment removed for export] *)
Lemma eqm_add : forall M a a' b b', M <> 0 -> a mod M = a' mod M -> b mod M = b' mod M -> (a + b) mod M = (a' + b') mod M.
Proof using . intros M a a' b b' HM Ha Hb.
  rewrite (Z.add_mod a b M HM), (Z.add_mod a' b' M HM), Ha, Hb. reflexivity. Qed.
Lemma eqm_add_comm : forall M a a' b b', M <> 0 -> a mod M = b' mod M -> b mod M = a' mod M -> (a + b) mod M = (a' + b') mod M.
Proof using . intros M a a' b b' HM Ha Hb. rewrite (Z.add_comm a' b'). apply eqm_add; assumption. Qed.
Lemma eqm_mul : forall M a a' c, M <> 0 -> a mod M = a' mod M -> (a * c) mod M = (a' * c) mod M.
Proof using . intros M a a' c HM Ha.
  rewrite (Z.mul_mod a c M HM), (Z.mul_mod a' c M HM), Ha. reflexivity. Qed.
Lemma eqm_sx16 : forall a a', a mod 2 ^ 16 = a' mod 2 ^ 16 -> szwrap 16 a mod 2 ^ 16 = a' mod 2 ^ 16.
Proof using . intros a a' Ha. rewrite szwrap_eqm by lia. exact Ha. Qed.

Ltac eqm16 :=
  first [ reflexivity
        | apply eqm_sx16; eqm16
        | apply eqm_mul; [lia | eqm16]
        | apply eqm_add; [lia | solve [eqm16] | solve [eqm16]]
        | apply eqm_add_comm; [lia | solve [eqm16] | solve [eqm16]] ].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition VB9 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 300); (36%nat, 600); (37%nat, 600);
   (38%nat, 16); (39%nat, 65536); (40%nat, 65536); (41%nat, 65536)].

Definition stC9 : cfg :=
  CFG BuildTree6_6p.FB6p [] [EVar 1%nat] [(addr! (AddrP.f_build_tree + 0x83c)); (addr! (AddrP.f_build_tree + 0x868)); (addr! (AddrP.f_build_tree + 0x880)); (addr! (AddrP.f_build_tree + 0x888))]
      [AV (EVar 32) 2976 2 4 (ELit 0);
       AV (EAdd (EVar 33) (EShl (EVar 36) 2)) 2 2 1 (EVar 36)].

Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with stC9 VB9 fuel dirs rds pins pv FC DL HP DP BC.

Local Ltac vfix :=
  repeat match goal with H : hv ?hh ?e = _ |- context [hv ?hh ?e] => rewrite !H end;
  repeat match goal with
         | H : pb ?a ?e = _ |- context [pb ?a ?e] => rewrite !H
         | H : wb ?a ?e = _ |- context [wb ?a ?e] => rewrite !H
         end.
Ltac side_closer ::=
  try solve [ assumption
            | nf; vfix; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; lazymatch goal with
                  | |- exists bs, rdn _ ?m (zw ?a) 2%nat = Some bs /\ bytes_le_to_Z bs = pb ?a0 ?i =>
                      match goal with H : cells _ m ?P 2 2%nat ?len (arr_get a0) |- _ =>
                        eapply (pb_read2 m P len a0 i a H); [lia | arr_range_auto | lia] end
                  end
            | nf; symex_read_auto
            | nf; vfix; symex_read_auto
            | nf; vfix;
              lazymatch goal with
              | |- exists bs, rdn ?sg ?m (zw ?a) ?w = Some bs /\ bytes_le_to_Z bs = arr_get ?tt ?i =>
                  match goal with H : cell sg m ?a' w (arr_get tt i) |- _ =>
                    first [constr_eq a a' | replace a with a' by lia];
                    eapply (cell_read_at sg m a' w _ _ H); rewrite Z.mod_small; [reflexivity | cbn; arr_range_auto] end
              end
            | nf; vfix; symex_store_auto
            | nf; vfix; symex_sok_auto
            | intros; first [apply BuildTree6_6p.extra_view_bound' | nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia]] ].

Local Ltac reg1G HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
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
Local Ltac regsG HR Hfr := repeat split; reg1G HR Hfr.

Local Ltac nf_in H :=
  let T := type of H in let T' := eval cbn [BuildTree6_1p.stF] in T in symex_recast H T'.

(* [comment removed for export] *)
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

Section PhaseI.
Variables (DL HP : arr) (HM : Z) (DP BC : arr) (OL SL MC : Z).
Local Abbreviation WI a := (U a DL HP 1 HM DP BC OL SL MC).
Local Abbreviation GCREGS := (BuildTree6_8p.GCREGS S sp t MC).
Hypothesis Hmc : 0 <= MC < E.
Hypothesis RBC : forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536.
Hypothesis LBC : arr_len BC = 16.
Hypothesis RDL : forall i, 0 <= i < tsize t -> 0 <= arr_get DL i < 65536.
Hypothesis LDL : arr_len DL = tsize t.
Hypothesis Hlen : forall i, 0 <= i <= MC -> 0 <= arr_get DL i <= 15.

(* [comment removed for export] *)
Definition NCX (m : word -> option byte) (nc : arr) : Prop :=
  forall i, 1 <= i <= 15 -> cell DPImg.psegs m (SP + 8 + 2 * i) 2 (arr_get nc i).

(* [comment removed for export] *)
Definition GI9 (m1 m : word -> option byte) (a nc : arr) : Prop :=
  CI m1 m (WI a) /\ arr_len a = tsize t /\ NCX m nc /\ arr_len nc = 16
  /\ (forall i, 1 <= i <= 15 -> 0 <= arr_get nc i < 65536).

(* [comment removed for export] *)
Definition IB (R : bvmap 5 word) : Prop :=
  getr R 18 = zw T /\ getr R 2 = zw SP /\ getr R 11 = zw (SP + 8) /\ getr R 12 = zw (MC + 1) /\ getr R 13 = zw 1.
Definition IBP : list (Z * expr) :=
  [(18, EVar 33); (2, EVar 34); (11, EAdd (EVar 34) (ELit 8)); (12, EAdd (EVar 37) (ELit 1)); (13, ELit 1)].
Definition HREGS (R : bvmap 5 word) (n : Z) : Prop := IB R /\ getr R 10 = zw n.
Definition HP9 : list (Z * expr) := IBP ++ [(10, EVar 36)].
(* [comment removed for export] *)
Definition RREGS (R : bvmap 5 word) (n len code res : Z) : Prop :=
  IB R /\ getr R 10 = zw n /\ getr R 14 = zw (T + n * 4) /\ getr R 17 = zw (len + 1)
  /\ getr R 15 = zw code /\ getr R 16 = zw res.
Definition RP9 : list (Z * expr) :=
  IBP ++ [(10, EVar 36); (14, EAdd (EVar 33) (EShl (EVar 36) 2)); (17, EAdd (EVar 38) (ELit 1)); (15, EVar 39); (16, EVar 40)].
(* [comment removed for export] *)
Definition WREGS (R : bvmap 5 word) (n v : Z) : Prop :=
  IB R /\ getr R 10 = zw n /\ getr R 14 = zw (T + n * 4) /\ getr R 5 = zw v.
Definition WP9 : list (Z * expr) :=
  IBP ++ [(10, EVar 36); (14, EAdd (EVar 33) (EShl (EVar 36) 2)); (5, EVar 41)].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition PRE9 (m : word -> option byte) (k : Z) : Prop :=
  forall i, 1 <= i < k -> cell DPImg.psegs m (SP + 8 + 2 * i) 2 (arr_get (NC BC) i).

Lemma pb_blc : forall i, 0 <= i < 16 -> pb BC i = arr_get BC i.
Proof using RBC. intros i Hi. unfold pb. apply Z.mod_small. apply RBC. exact Hi. Qed.

Lemma PRE9_write : forall m (k : nat) a0 v',
  PRE9 m (Z.of_nat k) -> (1 <= k <= 15)%nat -> a0 = SP + 8 + 2 * Z.of_nat k ->
  v' mod 2 ^ 16 = gcode (pb BC) k mod 2 ^ 16 ->
  PRE9 (wbytes m (zw a0) (Z_to_le_bytes 2 v')) (Z.of_nat k + 1).
Proof using Hmc Hsp RBC.
  intros m k a0 v' Hnc Hk -> Ev. pose proof Hsp as Hsp'. unfold PRE9 in *.
  intros i Hi. destruct (Z.eq_dec i (Z.of_nat k)) as [->|Hne].
  - replace (Z_to_le_bytes 2 v') with (Z_to_le_bytes 2 (arr_get (NC BC) (Z.of_nat k))).
    { apply cell_write_same; cbn; lia. }
    apply Z_to_le_bytes_eqm. change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16). rewrite Ev.
    rewrite (proj2 (NC_spec BC RBC) k) by lia.
    rewrite (gcode_ext (pb BC) (arr_get BC)) by (intros; apply pb_blc; lia).
    rewrite wrap16_mod. apply Z.mod_mod. lia.
  - apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). apply Hnc. lia.
Qed.

Lemma pro_blk : forall regs m1 m FC,
  CI m1 m (WI FC) -> arr_len FC = tsize t -> GCREGS regs ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x728)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x83c)) : word) m' s6p_rom)
    /\ HREGS R 0 /\ GI9 m1 m' FC (NC BC)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HLb Hmc Hsp LDL RBC RDL.
  intros regs m1 m FC HC LFC HR0. pose proof HC as HC'. open_ciT HC. destruct HR0 as (P8 & P18 & P19 & P2).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  run 80%nat [false] NoReads [(8, EAdd (EVar 32) (ELit 2976)); (18, EVar 33); (19, EVar 37); (2, EVar 34)]
      [S; T; SP; E; 0; MC; 0; 0; 0; 0] FC DL HP DP BC.
  lazymatch goal with
  | Hms : msteps _ _ (mkst ?R _ ?M _), HR : regs_ok _ _ ?R, Hfr : forall r, _ -> getr ?R r = _ |- _ =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [unfold HREGS, IB; regsG HR Hfr|];
      split; [| fr_weak Hfr];
      split; [ci_tower HB HRC HAG MS MP MF HFf M
                [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther] |]
  end.
  split; [exact LFC|].
  split; [| split; [exact (proj1 (NC_spec BC RBC)) | intros i Hi; apply NC_range; [exact RBC | lia]]].
  intros i Hi. apply (fun H : PRE9 _ 16 => H i ltac:(lia)).
  change 16 with (Z.of_nat 15 + 1). apply PRE9_write; [|lia|cbn; lia|nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16].
  change (Z.of_nat 15) with (Z.of_nat 14 + 1). apply PRE9_write; [|lia|cbn; lia|nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16].
  change (Z.of_nat 14) with (Z.of_nat 13 + 1). apply PRE9_write; [|lia|cbn; lia|nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16].
  change (Z.of_nat 13) with (Z.of_nat 12 + 1). apply PRE9_write; [|lia|cbn; lia|nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16].
  change (Z.of_nat 12) with (Z.of_nat 11 + 1). apply PRE9_write; [|lia|cbn; lia|nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16].
  change (Z.of_nat 11) with (Z.of_nat 10 + 1). apply PRE9_write; [|lia|cbn; lia|nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16].
  change (Z.of_nat 10) with (Z.of_nat 9 + 1). apply PRE9_write; [|lia|cbn; lia|nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16].
  change (Z.of_nat 9) with (Z.of_nat 8 + 1). apply PRE9_write; [|lia|cbn; lia|nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16].
  change (Z.of_nat 8) with (Z.of_nat 7 + 1). apply PRE9_write; [|lia|cbn; lia|nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16].
  change (Z.of_nat 7) with (Z.of_nat 6 + 1). apply PRE9_write; [|lia|cbn; lia|nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16].
  change (Z.of_nat 6) with (Z.of_nat 5 + 1). apply PRE9_write; [|lia|cbn; lia|nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16].
  change (Z.of_nat 5) with (Z.of_nat 4 + 1). apply PRE9_write; [|lia|cbn; lia|nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16].
  change (Z.of_nat 4) with (Z.of_nat 3 + 1). apply PRE9_write; [|lia|cbn; lia|nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16].
  change (Z.of_nat 3) with (Z.of_nat 2 + 1). apply PRE9_write; [|lia|cbn; lia|nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16].
  change (Z.of_nat 2) with (Z.of_nat 1 + 1). apply PRE9_write; [|lia|cbn; lia|nf; cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm16].
  intros j Hj. lia.
Qed.

Goal True. idtac "pro_blk OK". exact I. Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma loop2_WI : forall f a nc n,
  gen_codes_loop2 (Datatypes.S f) (WI a) t nc MC n =
    if n <=? MC then
      let len := arr_get DL n in
      if len =? 0 then gen_codes_loop2 f (WI a) t nc MC (n + 1)
      else
        let ncv := arr_get nc len in
        gen_codes_loop2 f (WI (arr_set a n (wrap16 (bi_reverse ncv len)))) t
                        (arr_set nc len (wrap16 (ncv + 1))) MC (n + 1)
    else WI a.
Proof using .
  intros. cbn [gen_codes_loop2]. rewrite bt_Len.
  destruct (n <=? MC); [|reflexivity]. cbv zeta.
  destruct (arr_get DL n =? 0); [reflexivity|]. unfold set_Code. rewrite bt_set_Freq. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma NCX_write : forall m nc l v b v',
  NCX m nc -> arr_len nc = 16 -> (forall i, 1 <= i <= 15 -> 0 <= arr_get nc i < 65536) ->
  1 <= l <= 15 -> b = SP + 8 + 2 * l -> Z_to_le_bytes 2 v' = Z_to_le_bytes 2 v ->
  NCX (wbytes m (zw b) (Z_to_le_bytes 2 v')) (arr_set nc l (wrap16 v))
  /\ arr_len (arr_set nc l (wrap16 v)) = 16
  /\ (forall i, 1 <= i <= 15 -> 0 <= arr_get (arr_set nc l (wrap16 v)) i < 65536).
Proof using Hmc Hsp.
  intros m nc l v b v' Hnc Lnc Rnc Hl -> Ev. pose proof Hsp as Hsp'. split; [|split].
  - intros j Hj. rewrite arr_get_set. unfold arr_inb. rewrite Lnc.
    destruct (Z.eq_dec l j) as [<-|Hne].
    + replace ((0 <=? l) && (l <? 16)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
      rewrite Z.eqb_refl, Ev.
      rewrite <- (SymExec.Z_to_le_bytes_mod 2 v). change (2 ^ (8 * Z.of_nat 2)) with 65536. rewrite <- wrap16_mod.
      apply cell_write_same; cbn; lia.
    + replace (l =? j) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb].
      apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). exact (Hnc j Hj).
  - rewrite arr_len_set. exact Lnc.
  - intros j Hj. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range' | exact (Rnc j Hj)].
Qed.

(* [comment removed for export] *)
Lemma NCX_other : forall m nc (b : Z) bs,
  NCX m nc -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (SP + 40 <= b \/ b + Z.of_nat (length bs) <= SP + 10) ->
  NCX (wbytes m (zw b) bs) nc.
Proof using Hmc Hsp.
  intros m nc b bs Hnc Hb Hbn Hd j Hj. pose proof Hsp as Hsp'.
  apply cell_write_other; try (cbn; lia). exact (Hnc j Hj).
Qed.

Lemma h_blk : forall regs m1 m a nc n,
  GI9 m1 m a nc -> HREGS regs n -> 0 <= n <= MC ->
  let len := arr_get DL n in
  if len =? 0 then
    exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x83c)) : word) m s6p_rom)
                     (mkst R (if n =? MC then ((waddr! (AddrP.f_build_tree + 0x888)) : word) else ((waddr! (AddrP.f_build_tree + 0x83c)) : word)) m s6p_rom)
      /\ HREGS R (n + 1)
      /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r)
  else
    exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x83c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x868)) : word) m' s6p_rom)
      /\ RREGS R n len (arr_get nc len) 0
      /\ GI9 m1 m' a (arr_set nc len (wrap16 (arr_get nc len + 1)))
      /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HLb Hlen Hmc Hsp LDL RDL.
  intros regs m1 m a nc n HG HR0 Hn. pose proof HG as (HC & La & Hnc & Lnc & Rnc). open_ciT HC.
  destruct HR0 as ((P18 & P2 & P11 & P12 & P13) & P10).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  assert (Vn : pb DL n = arr_get DL n) by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]).
  pose proof (Hlen n Hn) as Ln. cbv zeta.
  destruct (Z.eqb_spec (arr_get DL n) 0) as [C1|C1].
  - destruct (Z.eqb_spec n MC) as [C2|C2].
    + subst n. run 20%nat [true; true] NoReads HP9 [S; T; SP; E; MC; MC; 0; 0; 0; 0] a DL HP DP BC.
      exists R. split; [exact Hms|]. split; [unfold HREGS, IB; regsG HR Hfr | fr_weak Hfr].
    + run 20%nat [true; false] NoReads HP9 [S; T; SP; E; n; MC; 0; 0; 0; 0] a DL HP DP BC.
      exists R. split; [exact Hms|]. split; [unfold HREGS, IB; regsG HR Hfr | fr_weak Hfr].
  - set (len := arr_get DL n) in *.
    assert (Cl : cell DPImg.psegs m (SP + len * 2 ^ 1 + 8) 2 (arr_get nc len)).
    { replace (SP + len * 2 ^ 1 + 8) with (SP + 8 + 2 * len) by lia. apply Hnc. lia. }
    pose proof (Rnc len ltac:(lia)) as Rl.
    run 30%nat [false] [RVal (EVar 41)] HP9 [S; T; SP; E; n; MC; len; 0; 0; arr_get nc len] a DL HP DP BC.
    nf_in Hms. rewrite !Vn in Hms.
    lazymatch goal with
    | Hms : msteps _ _ (mkst ?R _ ?M _), HR : regs_ok _ _ ?R, Hfr : forall r, _ -> getr ?R r = _ |- _ =>
        exists R, M; split; [exact Hms|]; clear Hms;
        split; [unfold RREGS, IB; regsG HR Hfr|];
        split; [| fr_weak Hfr];
        split; [ci_tower HB HRC HAG MS MP MF HFf M [KOther] |]
    end.
    split; [exact La|].
    apply (NCX_write m nc len (arr_get nc len + 1)); [exact Hnc | exact Lnc | exact Rnc | lia | lia |].
    apply Z_to_le_bytes_eqm. nf. vfix. reflexivity.
Qed.

Goal True. idtac "h_blk OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma r_blk : forall regs m n len code res,
  RREGS regs n len code res -> 0 <= n <= MC -> 1 <= len <= 15 -> 0 <= code < 65536 -> 0 <= res < 65536 ->
  let v := Z.lor (code mod 2 ^ 1) res in
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x868)) : word) m s6p_rom)
                   (mkst R (if len =? 1 then ((waddr! (AddrP.f_build_tree + 0x880)) : word) else ((waddr! (AddrP.f_build_tree + 0x868)) : word)) m s6p_rom)
    /\ (if len =? 1 then WREGS R n v else RREGS R n (len - 1) (code / 2 ^ 1) (v * 2 ^ 1))
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using BC DL DP HLb HP Hmc Hsp.
  intros regs m n len code res HRg Hn Hl Hc Hr. cbv zeta.
  pose proof Hsp as Hsp'. pose proof Htt as Htt'. pose proof Hmc as Hmc'. pose proof elems_range as He.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'.
  destruct HRg as ((P18 & P2 & P11 & P12 & P13) & P10 & P14 & P17 & P15 & P16).
  destruct (Z.eqb_spec len 1) as [C1|C1].
  - subst len. run 20%nat [false] NoReads RP9 [S; T; SP; E; n; MC; 1; code; res; 0] (arr_make 1 0) DL HP DP BC.
    exists R. split; [exact Hms|]. split; [unfold WREGS, IB; regsG HR Hfr | fr_weak Hfr].
    all: rewrite (Z.lor_comm res); first [reflexivity | f_equal; lia].
  - run 20%nat [true] NoReads RP9 [S; T; SP; E; n; MC; len; code; res; 0] (arr_make 1 0) DL HP DP BC.
    exists R. split; [exact Hms|]. split; [unfold RREGS, IB; regsG HR Hfr | fr_weak Hfr].
    all: rewrite (Z.lor_comm res); first [reflexivity | f_equal; lia].
Qed.

Goal True. idtac "r_blk OK". exact I. Qed.

Lemma r_loop : forall k regs m n len code res,
  RREGS regs n len code res -> 0 <= n <= MC -> 1 <= len <= 15 -> len = Z.of_nat k ->
  0 <= code < 65536 -> 0 <= res < 2 ^ (16 - len) ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x868)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x880)) : word) m s6p_rom)
    /\ WREGS R n (brl code res len)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using BC DL DP HLb HP Hmc Hsp.
  induction k as [|k IH]; intros regs m n len code res HRg Hn Hl Hk Hc Hr; [lia|].
  assert (Hp : 2 ^ (16 - len) <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (Hr' : 0 <= res < 65536) by (change 65536 with (2 * 2 ^ 15); lia).
  assert (Hv : 0 <= Z.lor (code mod 2 ^ 1) res < 2 ^ (16 - len)).
  { apply lor_bit_bound; [lia | exact Hr |]. apply (Z.le_lt_trans _ (2 ^ 0)); [lia|]. apply Z.pow_lt_mono_r; lia. }
  assert (Hv31 : Z.lor (code mod 2 ^ 1) res < 2 ^ 31).
  { apply (Z.lt_le_trans _ (2 ^ (16 - len))); [lia|]. apply Z.pow_le_mono_r; lia. }
  pose proof (r_blk regs m n len code res HRg Hn Hl Hc Hr') as HB. cbv zeta in HB.
  set (v := Z.lor (code mod 2 ^ 1) res) in *.
  destruct (Z.eqb_spec len 1) as [C1|C1].
  - destruct HB as (R1 & Hms1 & HW1 & Hfr1). rewrite C1. rewrite brl_last by (subst v; lia).
    exists R1. split; [exact Hms1|]. split; [exact HW1 | exact Hfr1].
  - destruct HB as (R1 & Hms1 & HR1 & Hfr1).
    rewrite brl_step by (subst v; lia). fold v.
    destruct (IH R1 m n (len - 1) (code / 2 ^ 1) (v * 2 ^ 1) HR1 Hn ltac:(lia) ltac:(lia))
      as (R2 & Hms2 & HW2 & Hfr2).
    { change (2 ^ 1) with 2. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
    { replace (16 - (len - 1)) with (16 - len + 1) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia. }
    exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HW2|].
    intros r Hr0. rewrite (Hfr2 r Hr0). exact (Hfr1 r Hr0).
Qed.

Goal True. idtac "r_loop OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma w_blk : forall regs m1 m a nc n v,
  GI9 m1 m a nc -> WREGS regs n v -> 0 <= n <= MC -> 0 <= v < 65536 ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x880)) : word) m s6p_rom)
                      (mkst R (if n =? MC then ((waddr! (AddrP.f_build_tree + 0x888)) : word) else ((waddr! (AddrP.f_build_tree + 0x83c)) : word)) m' s6p_rom)
    /\ HREGS R (n + 1)
    /\ GI9 m1 m' (arr_set a n (wrap16 v)) nc
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HLb Hmc Hsp LDL RDL.
  intros regs m1 m a nc n v HG HW Hn Hv. pose proof HG as (HC & La & Hnc & Lnc & Rnc). open_ciT HC.
  destruct HW as ((P18 & P2 & P11 & P12 & P13) & P10 & P14 & P5).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  destruct (Z.eqb_spec n MC) as [C1|C1].
  - subst n. run 20%nat [true] NoReads WP9 [S; T; SP; E; MC; MC; 0; 0; 0; v] a DL HP DP BC.
    lazymatch goal with
    | Hms : msteps _ _ (mkst ?R _ ?M _), HR : regs_ok _ _ ?R, Hfr : forall r, _ -> getr ?R r = _ |- _ =>
        exists R, M; split; [exact Hms|]; clear Hms;
        split; [unfold HREGS, IB; regsG HR Hfr|];
        split; [| fr_weak Hfr];
        split; [ci_tower HB HRC HAG MS MP MF HFf M [KFc MC] |]
    end.
    split; [rewrite arr_len_set; exact La|]. split; [| split; [exact Lnc | exact Rnc]].
    apply NCX_other; [exact Hnc | lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia].
  - run 20%nat [false] NoReads WP9 [S; T; SP; E; n; MC; 0; 0; 0; v] a DL HP DP BC.
    lazymatch goal with
    | Hms : msteps _ _ (mkst ?R _ ?M _), HR : regs_ok _ _ ?R, Hfr : forall r, _ -> getr ?R r = _ |- _ =>
        exists R, M; split; [exact Hms|]; clear Hms;
        split; [unfold HREGS, IB; regsG HR Hfr|];
        split; [| fr_weak Hfr];
        split; [ci_tower HB HRC HAG MS MP MF HFf M [KFc n] |]
    end.
    split; [rewrite arr_len_set; exact La|]. split; [| split; [exact Lnc | exact Rnc]].
    apply NCX_other; [exact Hnc | lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia].
Qed.

Goal True. idtac "w_blk OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac frc2 a b := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr); exact (b r Hr).
Local Ltac frc3 a b c := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr), (b r Hr); exact (c r Hr).
Local Ltac frc4 a b c d := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr), (b r Hr), (c r Hr); exact (d r Hr).

Lemma loop_run : forall f n regs m1 m a nc,
  GI9 m1 m a nc -> HREGS regs n -> 0 <= n <= MC -> (Z.to_nat (MC - n) < f)%nat ->
  exists R m' a' nc',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x83c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x888)) : word) m' s6p_rom)
    /\ gen_codes_loop2 f (WI a) t nc MC n = WI a'
    /\ GI9 m1 m' a' nc'
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HLb Hlen Hmc Hsp LDL RDL.
  induction f as [|f IH]; intros n regs m1 m a nc HG HRn Hn Hf; [lia|].
  rewrite loop2_WI. replace (n <=? MC) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
  pose proof (h_blk regs m1 m a nc n HG HRn Hn) as HB. cbv zeta in HB.
  pose proof (Hlen n Hn) as Ln.
  destruct (Z.eqb_spec (arr_get DL n) 0) as [C1|C1].
  - destruct HB as (R1 & Hms1 & HH1 & Hfr1).
    destruct (Z.eqb_spec n MC) as [C2|C2].
    + subst n. rewrite loop2_out by lia.
      exists R1, m, a, nc. split; [exact Hms1|]. split; [reflexivity|]. split; [exact HG | exact Hfr1].
    + destruct (IH (n + 1) R1 m1 m a nc HG HH1 ltac:(lia) ltac:(lia)) as (R2 & m2 & a2 & nc2 & Hms2 & E2 & HG2 & Hfr2).
      exists R2, m2, a2, nc2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact E2|]. split; [exact HG2 | frc2 Hfr2 Hfr1].
  - destruct HB as (R1 & m1' & Hms1 & HR1 & HG1 & Hfr1).
    set (len := arr_get DL n) in *.
    pose proof HG as (_ & _ & _ & Lnc & Rnc).
    pose proof (Rnc len ltac:(lia)) as Hncv.
    destruct (r_loop (Z.to_nat len) R1 m1' n len (arr_get nc len) 0 HR1 Hn ltac:(lia) ltac:(lia) Hncv
                ltac:(split; [lia | apply Z.pow_pos_nonneg; lia])) as (R2 & Hms2 & HW2 & Hfr2).
    assert (Hbr : 0 <= brl (arr_get nc len) 0 len < 65536).
    { pose proof (brl_bound (Z.to_nat len) (arr_get nc len) 0) as B. cbv zeta in B.
      rewrite Z2Nat.id in B by lia. change (2 ^ 16) with 65536 in B.
      apply B; [lia | lia |]. split; [lia|]. apply Z.pow_pos_nonneg; lia. }
    rewrite <- bi_reverse_brl in HW2, Hbr by lia.
    destruct (w_blk R2 m1 m1' a _ n _ HG1 HW2 Hn Hbr) as (R3 & m3 & Hms3 & HH3 & HG3 & Hfr3).
    destruct (Z.eqb_spec n MC) as [C2|C2].
    + subst n. rewrite loop2_out by lia.
      exists R3, m3, (arr_set a MC (wrap16 (bi_reverse (arr_get nc len) len))), (arr_set nc len (wrap16 (arr_get nc len + 1))).
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
      split; [reflexivity|]. split; [exact HG3 | frc3 Hfr3 Hfr2 Hfr1].
    + destruct (IH (n + 1) R3 m1 m3 _ _ HG3 HH3 ltac:(lia) ltac:(lia)) as (R4 & m4 & a4 & nc4 & Hms4 & E4 & HG4 & Hfr4).
      exists R4, m4, a4, nc4.
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      split; [exact E4|]. split; [exact HG4 | frc4 Hfr4 Hfr3 Hfr2 Hfr1].
Qed.

Goal True. idtac "loop_run OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma i_phase : forall regs m1 m FC,
  CI m1 m (WI FC) -> GCREGS regs ->
  exists R m' FC',
    gen_codes (WI FC) t MC = WI FC'
    /\ msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_build_tree + 0x728)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_build_tree + 0x888)) : word) m' s6p_rom)
    /\ CI m1 m' (WI FC')
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HLb Hlen Hmc Hsp LDL RBC RDL.
  intros regs m1 m FC HC HR0.
  assert (LFC : arr_len FC = tsize t).
  { destruct HC as (HB & _). destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & HTL & _).
    pose proof (tree_lens_fc _ t HTL) as L. rewrite bt_tree_fc in L. exact L. }
  destruct (pro_blk regs m1 m FC HC LFC HR0) as (R1 & m' & Hms1 & HH1 & HG1 & Hfr1).
  destruct (loop_run (Datatypes.S (Z.to_nat MC)) 0 R1 m1 m' FC (NC BC) HG1 HH1 ltac:(lia) ltac:(lia))
    as (R2 & m2 & a2 & nc2 & Hms2 & E2 & HG2 & Hfr2).
  exists R2, m2, a2.
  split.
  { unfold gen_codes. rewrite bt_bl_count. fold (NC BC).
    replace (Z.to_nat (MC + 1)) with (Datatypes.S (Z.to_nat MC)) by lia. exact E2. }
  split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [exact (proj1 HG2)|].
  split; [rewrite (Hfr2 2%bv eq_refl); destruct HH1 as ((_ & P2 & _) & _); exact P2|].
  frc2 Hfr2 Hfr1.
Qed.

Goal True. idtac "i_phase OK". exact I. Qed.

End PhaseI.
End Walk.
End FXG.
