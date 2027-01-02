(*                   (zlib 1.4): the P twin of flush's 1.4                 (                                ) on the dsl plain 1.4 image, by        's route:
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p CompressBlk6_1p SendTree6_1p SendTree6_2p SendTree6_3p.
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
Variables (t : tree_id) (mc : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation SP := (sp - 80).
Local Abbreviation BRm := (BR6p F mem0 S p PBL).
(* [comment removed for export] *)
Local Abbreviation L i := (Len ds t i).
Local Abbreviation BC c := (arr_get (ds_bl_tree_fc ds) c).
Local Abbreviation BL c := (arr_get (ds_bl_tree_dl ds) c).

Hypothesis HH : STH F mem0 mem S p PBL ds ra sp t mc.

Let Hret : ret_ok ra := sth_ret _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := sth_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hfr80 : call_frame F mem S PB PBL sp 80 := sth_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := sth_br _ _ _ _ _ _ _ _ _ _ _ HH.
Let Ht : t = TL \/ t = TD := sth_t _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hmc : 0 <= mc /\ mc + 1 < tsize t := sth_mc _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15 := sth_len _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536 := sth_dl _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbC : forall c, 0 <= c < 39 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 65536 := sth_bc _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbL : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16 := sth_bl _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := sth_binv _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := sth_pbl _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 80 <= sp <= 2 ^ 63 := proj1 Hfr80.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.
(* [comment removed for export] *)
Local Abbreviation PURE := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.PURE PBL ds).
Local Abbreviation GI := (SendTree6_1p.GI S p PBL).
Local Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.CI F mem0 S p PBL ds).
Local Abbreviation PURE_send := (SendTree6_1p.PURE_send PBL ds).
Local Abbreviation PURE_Len := (SendTree6_1p.PURE_Len PBL ds t).
Local Abbreviation PURE_blc := (SendTree6_1p.PURE_blc PBL ds).
Local Abbreviation KREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.KREGS S sp t mc).
Local Abbreviation HREGS := (SendTree6_1p.HREGS S sp t mc).
Local Abbreviation DREGS := (SendTree6_1p.DREGS S sp t mc).
Local Abbreviation GREGS := (SendTree6_1p.GREGS S sp t mc).
Local Abbreviation stF := (SendTree6_1p.stF ds t).
Local Abbreviation FRAME := (SendTree6_1p.FRAME sp).
Local Abbreviation cnts0 := (SendTree6_1p.cnts0 ds t).
Local Abbreviation DP := SendTree6_2p.DP.
Local Abbreviation CIx := (SendTree6_3p.CIx F mem0 S p PBL ds).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [SendTree6_1p.stF].

(* [comment removed for export] *)
Local Ltac st_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = pb ?tt ?i =>
      match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
        eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite zw_u; reflexivity
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; st_read
            | zcond_close
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; apply pb_range ].

Local Ltac run_with vb fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs stC fuel dirs rdv pinsv vbv NoRegions pv NoVals (SendTree6_1p.stF ds t) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run fuel dirs rds pins pv := run_with VB fuel dirs rds pins pv.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex_dbg DPImg.psegs stC fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6p_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br HB HP :=
  let P1 := fresh "Pbinv" in let P2 := fresh "Pfc" in let P3 := fresh "Pdl" in let P4 := fresh "Plen" in let P5 := fresh "Plens" in
  pose proof HP as HP'; destruct HP' as (P1 & P2 & P3 & P4 & P5);
  let Hbv := fresh "Hbv" in let Hbb := fresh "Hbb" in let Hpd := fresh "Hpd" in
  pose proof P1 as HBI'; destruct HBI' as (Hbv & Hbb & Hpd);
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5940; dsred in C5936; dsred in Cpb;
  let TDl := fresh "TDl" in let BLc := fresh "BLc" in let BLd := fresh "BLd" in
  pose proof (arrays_dl DPImg.psegs _ _ _ t Har) as TDl; pose proof (arrays_fc DPImg.psegs _ _ _ TB Har) as BLc;
  pose proof (arrays_dl DPImg.psegs _ _ _ TB Har) as BLd; cbn [toff tsize] in BLc, BLd;
  (* [comment removed for export] *)
  rewrite ?tree_dl_set_bi_buf in TDl; rewrite ?tree_fc_set_bi_buf in BLc; rewrite ?tree_dl_set_bi_buf in BLd;
  try rewrite (P3 t) in TDl; try rewrite (P2 TB) in BLc; try rewrite (P3 TB) in BLd;
  cbn [tree_fc tree_dl] in BLc, BLd;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  clear Hsc Har;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Hmc' := fresh "Hmc'" in pose proof Hmc as Hmc'.

(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.KREGS; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A;
            first [ reflexivity | f_equal; lia
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] ]
  end.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | assumption | f_equal; lia | f_equal; f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                           | apply mod16_congr; lia
                           | apply mod16_up; lia
                           | rewrite land16_mod; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | rewrite ?szwrap32_mod16, ?Z.mod_mod by lia; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; first [reflexivity | apply mod16_congr; lia | apply mod16_up; lia]
                          | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply wrap16_id'; lia
                          | apply land16_wrap16; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply land16_range ].
(* [comment removed for export] *)
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia
                        | lazymatch goal with H : RBr _ _ _ |- _ => exact H end
                        | apply Z.mod_small; lia ].

(* [comment removed for export] *)
Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply srl_eq'; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
(* [comment removed for export] *)
Local Ltac rb_flush r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply srl_eq'; [vrange | vwrap | lia].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
(* [comment removed for export] *)
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac rb_keep r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr].
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
(* [comment removed for export] *)
Local Ltac sll_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; f_equal; lia.
Local Ltac sll_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); f_equal; lia.
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

(* [comment removed for export] *)
Local Ltac site_fin Hms HR Hfr HB HP HAG tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [pure_fin HP | ag_tower HAG] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
Local Ltac site_finx Hms HR Hfr HB HP HAG tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eexists; eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [pure_fin HP | ag_tower HAG] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
Local Ltac cnt_reg HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    rewrite ?lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    vm_compute; reflexivity
  end.

Local Ltac kd H := destruct H as (K10 & K11 & K12 & K13 & K16 & K17 & K5 & K6 & K7 & K28 & K29 & K30 & K31 & K2).

Local Ltac dregs H := destruct H as (HK & P8 & P15 & P14 & P18 & P9 & P19 & P20 & P21).

(* [comment removed for export] *)
Definition XZREGS (R : bvmap 5 word) (n nl v : Z) (s : deflate_state) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_4p.FXG.Walk.KREGS R /\ getr R 8 = zw 0 /\ getr R 15 = zw (n + 1) /\ getr R 14 = zw nl
  /\ RBr 9%bv R s /\ getr R 19 = zw (ds_bi_valid s) /\ getr R 18 = zw (v + 65536)
  /\ getr R 20 = zw (zaluw ALU_SLL (v + 65536) (ds_bi_valid s)).
Local Ltac xzregs H := destruct H as (HK & P8 & P15 & P14 & HRB & P19 & P18 & P20).

Definition XZP : list (Z * expr) :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.KP ++ [(8, ELit 0); (15, EAdd (EVar 38) (ELit 1)); (14, EVar 40); (9, EVar 48); (19, EVar 35);
         (18, EAdd (EVar 46) (ELit 65536)); (20, EVar 49)].

(* [comment removed for export] *)
Definition XZ10 (s : deflate_state) : word := if 14 <=? ds_bi_valid s then ((waddr! (AddrP.f_send_tree + 0x460)) : word) else ((waddr! (AddrP.f_send_tree + 0x20c)) : word).
Definition XZ138 (s : deflate_state) : word := if 10 <=? ds_bi_valid s then ((waddr! (AddrP.f_send_tree + 0x4d8)) : word) else ((waddr! (AddrP.f_send_tree + 0x314)) : word).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac z1_fin Hms HR Hfr HB HPu HAG Efc Edl flush :=
  lazymatch flush with
  | true =>
    site_finx Hms HR Hfr HB HPu HAG ltac:(st_flush ltac:(nf; rewrite ?Efc, ?Edl))
      ltac:(split; [| fr_weak Hfr]; unfold XZREGS; split; [kregs HR Hfr|]; repeat split;
            first [ rb_flush (9%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | bv_flush (19%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl)
                  | sll_flush (20%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | reg1 HR Hfr ])
  | false =>
    site_finx Hms HR Hfr HB HPu HAG ltac:(st_keep ltac:(nf; rewrite ?Efc, ?Edl))
      ltac:(split; [| fr_weak Hfr]; unfold XZREGS; split; [kregs HR Hfr|]; repeat split;
            first [ rb_keep (9%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | bv_keep (19%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl)
                  | sll_keep (20%bv : reg) HR ltac:(nf; rewrite ?Efc, ?Edl) | reg1 HR Hfr ])
  end.

Lemma z10a : forall regs m0 m s n pl nl k mx mn,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_4p.FXG.Walk.CI m0 m s -> DREGS regs n pl 0 nl k mx mn -> 0 <= n <= mc -> 0 <= nl < 65536 ->
  2 <= k <= 9 -> mn <= k + 1 -> 0 <= mn < 10 -> 0 <= mx <= 138 -> (pl = -1 \/ 0 <= pl <= 15) ->
  sb_room PBL s (BL 17) ->
  let s' := send_bits s (BC 17) (BL 17) in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0xc0)) : word) m s6p_rom) (mkst R (XZ10 s') m' s6p_rom)
    /\ CIx m0 m' s'
    /\ (XZREGS R n nl (k - 2) s'
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r)).
Proof using HLb HPBL HbC HbL Hmc Hsp.
  intros regs m0 m s n pl nl k mx mn (HB & HPu & HAG) HD Hn Hnl Hk Hkm Hmn Hmx Hpl Hroom. cbv zeta.
  open_br HB HPu. dregs HD. kd HK. clear P21.
  pose proof (HbC 17 ltac:(lia)) as Vfc. pose proof (HbL 17 ltac:(lia)) as Vdl.
  assert (Efc : pb (ds_bl_tree_fc ds) 17 = BC 17) by (apply pb_small; exact Vfc).
  assert (Edl : pb (ds_bl_tree_dl ds) 17 = BL 17) by (apply pb_small; lia).
  unfold sb_room, Buf_size in Hroom. unfold XZ10.
  destruct (Z.ltb_spec (16 - BL 17) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - assert (Ebv : ds_bi_valid (send_bits s (BC 17) (BL 17)) = ds_bi_valid s + BL 17 - 16)
      by (rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid; reflexivity).
    rewrite Ebv. destruct (Z.leb_spec 14 (ds_bi_valid s + BL 17 - 16)) as [C2|C2].
    + run 80%nat [true; true; false; false; true]
          [RVal (EVar 35); RVal (EVar 47); RVal (EApp1 2 (ELit 17)); RVal (EApp1 1 (ELit 17)); RVal (EVar 34); RVal (EVar 33)]
          (DP []) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; k; 0; mx; mn; SP; 0; ds_bi_buf s].
      z1_fin Hms HR Hfr HB HPu HAG Efc Edl true.
    + run 80%nat [true; true; false; false; false]
          [RVal (EVar 35); RVal (EVar 47); RVal (EApp1 2 (ELit 17)); RVal (EApp1 1 (ELit 17)); RVal (EVar 34); RVal (EVar 33)]
          (DP []) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; k; 0; mx; mn; SP; 0; ds_bi_buf s].
      z1_fin Hms HR Hfr HB HPu HAG Efc Edl true.
  - assert (Ebv : ds_bi_valid (send_bits s (BC 17) (BL 17)) = ds_bi_valid s + BL 17)
      by (rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid; reflexivity).
    rewrite Ebv. destruct (Z.leb_spec 14 (ds_bi_valid s + BL 17)) as [C2|C2].
    + run 80%nat [true; true; false; true; false]
          [RVal (EVar 35); RVal (EVar 47); RVal (EApp1 2 (ELit 17)); RVal (EApp1 1 (ELit 17))]
          (DP []) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; k; 0; mx; mn; SP; 0; ds_bi_buf s].
      z1_fin Hms HR Hfr HB HPu HAG Efc Edl false.
    + run 80%nat [true; true; false; true; true]
          [RVal (EVar 35); RVal (EVar 47); RVal (EApp1 2 (ELit 17)); RVal (EApp1 1 (ELit 17))]
          (DP []) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; k; 0; mx; mn; SP; 0; ds_bi_buf s].
      z1_fin Hms HR Hfr HB HPu HAG Efc Edl false.
Qed.

Lemma z138a : forall regs m0 m s n pl nl k mx mn,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_4p.FXG.Walk.CI m0 m s -> DREGS regs n pl 0 nl k mx mn -> 0 <= n <= mc -> 0 <= nl < 65536 ->
  10 <= k <= 137 -> mn <= k + 1 -> 0 <= mn < 10 -> 0 <= mx <= 138 -> (pl = -1 \/ 0 <= pl <= 15) ->
  sb_room PBL s (BL 18) ->
  let s' := send_bits s (BC 18) (BL 18) in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0xc0)) : word) m s6p_rom) (mkst R (XZ138 s') m' s6p_rom)
    /\ CIx m0 m' s'
    /\ (XZREGS R n nl (k - 10) s'
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r)).
Proof using HLb HPBL HbC HbL Hmc Hsp.
  intros regs m0 m s n pl nl k mx mn (HB & HPu & HAG) HD Hn Hnl Hk Hkm Hmn Hmx Hpl Hroom. cbv zeta.
  open_br HB HPu. dregs HD. kd HK. clear P21.
  pose proof (HbC 18 ltac:(lia)) as Vfc. pose proof (HbL 18 ltac:(lia)) as Vdl.
  assert (Efc : pb (ds_bl_tree_fc ds) 18 = BC 18) by (apply pb_small; exact Vfc).
  assert (Edl : pb (ds_bl_tree_dl ds) 18 = BL 18) by (apply pb_small; lia).
  unfold sb_room, Buf_size in Hroom. unfold XZ138.
  destruct (Z.ltb_spec (16 - BL 18) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - assert (Ebv : ds_bi_valid (send_bits s (BC 18) (BL 18)) = ds_bi_valid s + BL 18 - 16)
      by (rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid; reflexivity).
    rewrite Ebv. destruct (Z.leb_spec 10 (ds_bi_valid s + BL 18 - 16)) as [C2|C2].
    + run 80%nat [true; true; true; false; true]
          [RVal (EVar 35); RVal (EVar 47); RVal (EApp1 2 (ELit 18)); RVal (EApp1 1 (ELit 18)); RVal (EVar 34); RVal (EVar 33)]
          (DP []) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; k; 0; mx; mn; SP; 0; ds_bi_buf s].
      z1_fin Hms HR Hfr HB HPu HAG Efc Edl true.
    + run 80%nat [true; true; true; false; false]
          [RVal (EVar 35); RVal (EVar 47); RVal (EApp1 2 (ELit 18)); RVal (EApp1 1 (ELit 18)); RVal (EVar 34); RVal (EVar 33)]
          (DP []) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; k; 0; mx; mn; SP; 0; ds_bi_buf s].
      z1_fin Hms HR Hfr HB HPu HAG Efc Edl true.
  - assert (Ebv : ds_bi_valid (send_bits s (BC 18) (BL 18)) = ds_bi_valid s + BL 18)
      by (rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid; reflexivity).
    rewrite Ebv. destruct (Z.leb_spec 10 (ds_bi_valid s + BL 18)) as [C2|C2].
    + run 80%nat [true; true; true; true; false]
          [RVal (EVar 35); RVal (EVar 47); RVal (EApp1 2 (ELit 18)); RVal (EApp1 1 (ELit 18))]
          (DP []) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; k; 0; mx; mn; SP; 0; ds_bi_buf s].
      z1_fin Hms HR Hfr HB HPu HAG Efc Edl false.
    + run 80%nat [true; true; true; true; true]
          [RVal (EVar 35); RVal (EVar 47); RVal (EApp1 2 (ELit 18)); RVal (EApp1 1 (ELit 18))]
          (DP []) [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; k; 0; mx; mn; SP; 0; ds_bi_buf s].
      z1_fin Hms HR Hfr HB HPu HAG Efc Edl false.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma z10k : forall regs m0 m s n nl v,
  CIx m0 m s -> XZREGS regs n nl v s -> 0 <= n <= mc -> 0 <= nl < 65536 -> 0 <= v < 200 ->
  0 <= ds_bi_valid s <= 13 -> True ->
  let s' := send_bits s v 3 in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0x20c)) : word) m s6p_rom) (mkst R (TGT nl) m' s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_4p.FXG.Walk.CI m0 m' s'
    /\ (GREGS R n 0 nl /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r)).
Proof using HLb HPBL Hmc Hsp.
  intros regs m0 m s n nl v ((j & HB) & HPu & HAG) HX Hn Hnl Hv Hbv Hroom. cbv zeta.
  open_br HB HPu. xzregs HX. kd HK.
  pose proof (u64_range (getr regs 9)) as U9. pose proof (zaluw_u64 ALU_SLL (v + 65536) (ds_bi_valid s)) as U20.
  unfold TGT. destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - run 80%nat [false] NoReads XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; v; 0;
         bv_unsigned (getr regs 9); zaluw ALU_SLL (v + 65536) (ds_bi_valid s)].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run 80%nat [true] NoReads XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; v; 0;
         bv_unsigned (getr regs 9); zaluw ALU_SLL (v + 65536) (ds_bi_valid s)].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
Qed.

Lemma z10f : forall regs m0 m s n nl v,
  CIx m0 m s -> XZREGS regs n nl v s -> 0 <= n <= mc -> 0 <= nl < 65536 -> 0 <= v < 200 ->
  14 <= ds_bi_valid s <= 16 -> ds_pending s + 2 <= PBL ->
  let s' := send_bits s v 3 in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0x460)) : word) m s6p_rom) (mkst R (TGT nl) m' s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_4p.FXG.Walk.CI m0 m' s'
    /\ (GREGS R n 0 nl /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r)).
Proof using HLb Hmc Hsp.
  intros regs m0 m s n nl v ((j & HB) & HPu & HAG) HX Hn Hnl Hv Hbv Hroom. cbv zeta.
  open_br HB HPu. xzregs HX. kd HK.
  pose proof (u64_range (getr regs 9)) as U9. pose proof (zaluw_u64 ALU_SLL (v + 65536) (ds_bi_valid s)) as U20.
  unfold TGT. destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - run 80%nat [false] [RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; v; 0;
         bv_unsigned (getr regs 9); zaluw ALU_SLL (v + 65536) (ds_bi_valid s)].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run 80%nat [true] [RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; v; 0;
         bv_unsigned (getr regs 9); zaluw ALU_SLL (v + 65536) (ds_bi_valid s)].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
Qed.

Lemma z138k : forall regs m0 m s n nl v,
  CIx m0 m s -> XZREGS regs n nl v s -> 0 <= n <= mc -> 0 <= nl < 65536 -> 0 <= v < 200 ->
  0 <= ds_bi_valid s <= 9 -> True ->
  let s' := send_bits s v 7 in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0x314)) : word) m s6p_rom) (mkst R (TGT nl) m' s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_4p.FXG.Walk.CI m0 m' s'
    /\ (GREGS R n 0 nl /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r)).
Proof using HLb HPBL Hmc Hsp.
  intros regs m0 m s n nl v ((j & HB) & HPu & HAG) HX Hn Hnl Hv Hbv Hroom. cbv zeta.
  open_br HB HPu. xzregs HX. kd HK.
  pose proof (u64_range (getr regs 9)) as U9. pose proof (zaluw_u64 ALU_SLL (v + 65536) (ds_bi_valid s)) as U20.
  unfold TGT. destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - run 80%nat [false] NoReads XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; v; 0;
         bv_unsigned (getr regs 9); zaluw ALU_SLL (v + 65536) (ds_bi_valid s)].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run 80%nat [true] NoReads XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; v; 0;
         bv_unsigned (getr regs 9); zaluw ALU_SLL (v + 65536) (ds_bi_valid s)].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
Qed.

Lemma z138f : forall regs m0 m s n nl v,
  CIx m0 m s -> XZREGS regs n nl v s -> 0 <= n <= mc -> 0 <= nl < 65536 -> 0 <= v < 200 ->
  10 <= ds_bi_valid s <= 16 -> ds_pending s + 2 <= PBL ->
  let s' := send_bits s v 7 in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0x4d8)) : word) m s6p_rom) (mkst R (TGT nl) m' s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_4p.FXG.Walk.CI m0 m' s'
    /\ (GREGS R n 0 nl /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r)).
Proof using HLb Hmc Hsp.
  intros regs m0 m s n nl v ((j & HB) & HPu & HAG) HX Hn Hnl Hv Hbv Hroom. cbv zeta.
  open_br HB HPu. xzregs HX. kd HK.
  pose proof (u64_range (getr regs 9)) as U9. pose proof (zaluw_u64 ALU_SLL (v + 65536) (ds_bi_valid s)) as U20.
  unfold TGT. destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - run 80%nat [false] [RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; v; 0;
         bv_unsigned (getr regs 9); zaluw ALU_SLL (v + 65536) (ds_bi_valid s)].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run 80%nat [true] [RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; v; 0;
         bv_unsigned (getr regs 9); zaluw ALU_SLL (v + 65536) (ds_bi_valid s)].
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac frc3 a b c := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr), (b r Hr); exact (c r Hr).

Lemma z10b : forall regs m0 m s1 n nl v,
  CIx m0 m s1 -> XZREGS regs n nl v s1 -> 0 <= n <= mc -> 0 <= nl < 65536 -> 0 <= v < 200 ->
  sb_room PBL s1 3 ->
  exists R m',
    msteps DPImg.psegs (mkst regs (XZ10 s1) m s6p_rom) (mkst R (TGT nl) m' s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_4p.FXG.Walk.CI m0 m' (send_bits s1 v 3)
    /\ (GREGS R n 0 nl /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r)).
Proof using HLb HPBL Hmc Hsp.
  intros regs m0 m s1 n nl v HCx HX Hn Hnl Hv Hroom.
  pose proof HCx as (_ & (HBI & _) & _). destruct HBI as (Hbv & Hbb & Hpd).
  unfold sb_room, Buf_size in Hroom. unfold XZ10.
  destruct (Z.leb_spec 14 (ds_bi_valid s1)) as [C2|C2].
  - exact (z10f regs m0 m s1 n nl v HCx HX Hn Hnl Hv ltac:(lia) ltac:(lia)).
  - exact (z10k regs m0 m s1 n nl v HCx HX Hn Hnl Hv ltac:(lia) I).
Qed.

Lemma z138b : forall regs m0 m s1 n nl v,
  CIx m0 m s1 -> XZREGS regs n nl v s1 -> 0 <= n <= mc -> 0 <= nl < 65536 -> 0 <= v < 200 ->
  sb_room PBL s1 7 ->
  exists R m',
    msteps DPImg.psegs (mkst regs (XZ138 s1) m s6p_rom) (mkst R (TGT nl) m' s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_4p.FXG.Walk.CI m0 m' (send_bits s1 v 7)
    /\ (GREGS R n 0 nl /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r)).
Proof using HLb HPBL Hmc Hsp.
  intros regs m0 m s1 n nl v HCx HX Hn Hnl Hv Hroom.
  pose proof HCx as (_ & (HBI & _) & _). destruct HBI as (Hbv & Hbb & Hpd).
  unfold sb_room, Buf_size in Hroom. unfold XZ138.
  destruct (Z.leb_spec 10 (ds_bi_valid s1)) as [C2|C2].
  - exact (z138f regs m0 m s1 n nl v HCx HX Hn Hnl Hv ltac:(lia) ltac:(lia)).
  - exact (z138k regs m0 m s1 n nl v HCx HX Hn Hnl Hv ltac:(lia) I).
Qed.

Lemma z_arm : forall regs m0 m s n pl nl k mx mn,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_4p.FXG.Walk.CI m0 m s -> DREGS regs n pl 0 nl k mx mn -> 0 <= n <= mc -> 0 <= nl < 65536 ->
  2 <= k -> mn <= k + 1 -> k + 1 <= 138 -> 0 <= mn < 10 -> 0 <= mx <= 138 -> (pl = -1 \/ 0 <= pl <= 15) ->
  let cs := if k + 1 <=? 10 then [(BC 17, BL 17); (k + 1 - 3, 3)] else [(BC 18, BL 18); (k + 1 - 11, 7)] in
  sbs_ok PBL s cs ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_send_tree + 0xc0)) : word) m s6p_rom) (mkst R (TGT nl) m' s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_4p.FXG.Walk.CI m0 m' (sbs_run s cs)
    /\ GREGS R n 0 nl
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.SendTree6_1p.CLOBI = false -> getr R r = getr regs r).
Proof using HLb HPBL HbC HbL Hmc Hsp.
  intros regs m0 m s n pl nl k mx mn HC HD Hn Hnl Hk Hkm Hk1 Hmn Hmx Hpl. cbv zeta.
  destruct (Z.leb_spec (k + 1) 10) as [Ck|Ck]; cbn [sbs_ok sbs_run]; intros (_ & Hr1 & _ & Hr2 & _).
  - destruct (z10a regs m0 m s n pl nl k mx mn HC HD Hn Hnl ltac:(lia) Hkm Hmn Hmx Hpl Hr1) as (R1 & m1 & Hms1 & HCx1 & HX1 & Hfr1).
    replace (k + 1 - 3) with (k - 2) by lia.
    destruct (z10b R1 m0 m1 _ n nl (k - 2) HCx1 HX1 Hn Hnl ltac:(lia) Hr2) as (R2 & m2 & Hms2 & HC2 & HG2 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HC2|]. split; [exact HG2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - destruct (z138a regs m0 m s n pl nl k mx mn HC HD Hn Hnl ltac:(lia) Hkm Hmn Hmx Hpl Hr1) as (R1 & m1 & Hms1 & HCx1 & HX1 & Hfr1).
    replace (k + 1 - 11) with (k - 10) by lia.
    destruct (z138b R1 m0 m1 _ n nl (k - 10) HCx1 HX1 Hn Hnl ltac:(lia) Hr2) as (R2 & m2 & Hms2 & HC2 & HG2 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HC2|]. split; [exact HG2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.
End Walk.
End FXG.
