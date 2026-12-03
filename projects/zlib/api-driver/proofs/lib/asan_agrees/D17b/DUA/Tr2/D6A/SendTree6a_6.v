(*           (                ,    ): the 11-15 image bound literal of `rng RNG` is written in the approved span form
   `rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)` (as the r2 imports SendTree6a_1 / LmatchApi6a and BtFrameFk6a) *)
(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 3e897dc1705eb8de095d9c225dabd948 *)
(* assembled by                *)
(* unit-d            (ASan trees.c): send_tree on the dsl ASan image, part 6.
   r1 (unit-d, S17): the shadow base's GOT slot / variable through AddrA's names (the same numerals at set 16), not
   typed. REPLACE on cbbddd8f. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import CompressBlk6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require SendTree6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TrAlign6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SendTree6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import BuildTreeLib.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* the sites' stops (see part 1's header) *)
Definition stCA : cfg :=
  CFG [(0%nat, 65536); (1%nat, 65536); (2%nat, 65536)] [] [EVar 1%nat]
      [(addr! (AddrA.f_send_tree + 0xfc)); (addr! (AddrA.f_send_tree + 0xf0)); (addr! (AddrA.f_send_tree + 0x130));
       (addr! (AddrA.f_send_tree + 0x154)); (addr! (AddrA.f_send_tree + 0x25c)); (addr! (AddrA.f_send_tree + 0x2ec));
       (addr! (AddrA.f_send_tree + 0x600)); (addr! (AddrA.f_send_tree + 0x708)); (addr! (AddrA.f_send_tree + 0x3f8));
       (addr! (AddrA.f_send_tree + 0x7f4)); (addr! (AddrA.f_send_tree + 0x8c4)); (addr! (AddrA.f_send_tree + 0x9d0))] [].
(* U's VB *)
Definition VBS : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 17); (36%nat, 2 ^ 63); (37%nat, 600); (38%nat, 600);
   (39%nat, 16); (40%nat, 65536); (41%nat, 200); (42%nat, 65536); (43%nat, 200); (44%nat, 10); (45%nat, 2 ^ 63);
   (46%nat, 200); (47%nat, 65536); (48%nat, 2 ^ 64);
   (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 64); (52%nat, 2 ^ 64); (53%nat, 2 ^ 64); (54%nat, 2 ^ 64);
   (55%nat, 2 ^ 64); (56%nat, 2 ^ 64); (57%nat, 2 ^ 64); (58%nat, 2 ^ 64); (59%nat, 2 ^ 64); (60%nat, 2 ^ 64);
   (61%nat, 2 ^ 64)].

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (t : tree_id) (mc : Z) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation SP := (sp - 160).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).
Local Abbreviation L i := (Len ds t i).
Local Abbreviation BC c := (arr_get (ds_bl_tree_fc ds) c).
Local Abbreviation BL c := (arr_get (ds_bl_tree_dl ds) c).

Hypothesis HH : SendTree6a_1.STHa F mem0 mem S p PBL ds ra sp t mc RNG.

Let HLb : BRH F S p PBL := SendTree6a_1.sta_L _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HCF : call_frame F mem S PB PBL sp ST_FRAME6a := SendTree6a_1.sta_fr _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Ht : t = TL \/ t = TD := SendTree6a_1.sta_t _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hmc : 0 <= mc /\ mc + 1 < tsize t := SendTree6a_1.sta_mc _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15 := SendTree6a_1.sta_len _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536 :=
  SendTree6a_1.sta_dl _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbC : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 2 ^ 15 :=
  SendTree6a_1.sta_bc _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbL : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16 :=
  SendTree6a_1.sta_bl _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := SendTree6a_1.sta_pbl _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HUB : UBT S p := SendTree6a_1.sta_ub _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := SendTree6a_1.sta_AS _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAP : amem_rng PB PBL := SendTree6a_1.sta_AP _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSPH : HIGHMEM_LO + ST_FRAME6a <= sp := SendTree6a_1.sta_SPH _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSP47 : sp <= 2 ^ 47 := SendTree6a_1.sta_SP47 _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) := SendTree6a_1.sta_RI _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - ST_FRAME6a) ST_FRAME6a := SendTree6a_1.sta_RF _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := SendTree6a_1.sta_RS _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) := SendTree6a_1.sta_RSs _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRP : rng RNG PB PBL := SendTree6a_1.sta_RP _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRPs : rng RNG (shadow_of PB) (Z.of_nat (nshz PB PBL)) := SendTree6a_1.sta_RPs _ _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation PURE := (SendTree6a_1.PURE PBL ds).
Local Abbreviation GI := (SendTree6a_1.GI S p PBL).
Local Abbreviation GIF := (SendTree6a_1.GIF S p PBL sp).
Local Abbreviation CI := (SendTree6a_1.CI F mem0 S p PBL ds).
Local Abbreviation FRMS := (SendTree6a_1.FRMS S sp).
Local Abbreviation KREGSA := (SendTree6a_1.KREGSA S sp t mc).
Local Abbreviation HREGSA := (SendTree6a_1.HREGSA S sp t mc).
Local Abbreviation DREGSA := (SendTree6a_1.DREGSA S sp t mc).
Local Abbreviation E2REGSA := (SendTree6a_1.E2REGSA S sp t mc).
Local Abbreviation RREGSA := (SendTree6a_1.RREGSA S sp t mc).
Local Abbreviation R6REGSA := (SendTree6a_1.R6REGSA S sp t mc).
Local Abbreviation R6BREGSA := (SendTree6a_1.R6BREGSA S sp t mc).
Local Abbreviation ZREGSA := (SendTree6a_1.ZREGSA S sp t mc).
Local Abbreviation Z3REGSA := (SendTree6a_1.Z3REGSA S sp t mc).
Local Abbreviation GREGSA := (SendTree6a_1.GREGSA S sp t mc).
Local Abbreviation JREGSA := (SendTree6a_1.JREGSA S sp t mc).
Local Abbreviation CLOBI := SendTree6a_1.CLOBI.
Local Abbreviation KP := (SendTree6a_1.KP).
Local Abbreviation SHP := (SendTree6a_1.SHP).
Local Abbreviation stF := (SendTree6a_1.stF ds t).
Local Abbreviation SHM_of := (SendTree6a_1.SHM_of F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation agree_GIF_GI := (SendTree6a_1.agree_GIF_GI F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation PURE_send := (SendTree6a_1.PURE_send PBL ds).
Local Abbreviation Htt2 := (SendTree6a_1.Htt2 F mem0 mem S p PBL ds ra sp t mc RNG HH).

(* the footprint: each object, and each object's shadow in the division form the checks compute *)
Lemma HRF' : rng RNG (sp - 160) 160.
Proof. exact HRF. Qed.
Lemma HRS' : rng RNG S 5968.
Proof. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRSs]. Qed.
Lemma HRPd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof. pose proof HLb as (_ & HPB & _). apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRPs]. Qed.
Lemma HAS5 : amem_rng S 5968.
Proof. exact HAS. Qed.
Lemma HAF : amem_rng (sp - 160) 160.
Proof. pose proof HSPH. pose proof HSP47. unfold amem_rng, SHB, HIGHMEM_LO, ST_FRAME6a in *. lia. Qed.
Lemma div2_as_div8 : forall X, X / 2 ^ 1 = (X * 4) / 2 ^ 3.
Proof. intros X. change (2 ^ 1) with 2. change (2 ^ 3) with (2 * 4). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.
Lemma div4_as_div8 : forall X, X / 2 ^ 2 = (X * 2) / 2 ^ 3.
Proof. intros X. change (2 ^ 2) with 4. change (2 ^ 3) with (4 * 2). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.

Local Ltac nf := cbn [SendTree6a_1.stF].
(*           (    , proof only;            's                 edit, credit            ): keep only the Z-arithmetic
   facts before a whole-context Z.div_mod_to_equations. The 11-15 tactics stay as the fallback of each first [..]. *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
Local Ltac symexF_acc_hook0 ::=
  nf; rewrite ?div2_as_div8, ?div4_as_div8; lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => acc_div HRPd
      | _ => acc_div HRSd
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
      | context [p_pending_buf p] => acc_by HRP
      | context [S] => acc_by HRS'
      | _ => acc_by HRI
      end
  end.

Local Ltac umod1 := first [ rewrite zmod64_neg by lia; lia | rewrite Z.mod_small by lia; lia ].
Local Ltac umod := first [ umod1 | match goal with Hc : _ \/ _ = _ |- _ => destruct Hc; umod1 end
                         | match goal with Hc : _ < _ \/ _ |- _ => destruct Hc; umod1 end ].
Local Ltac zc :=
  change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *;
  repeat (rewrite (szwrap_small 32) by lia);
  first [ lazymatch goal with
          | |- _ mod _ = 0 => keep_mod_facts; Z.to_euclidean_division_equations; lia
          end
        | zcond_close
        | umod ].

(* a shadow byte of one object apart from a store into another (sh_sep's match cannot take one range twice) *)
Local Ltac sepA :=
  first [ apply (sh_apart_sub S 5968 S 5968 _ _ _ HAS5 HAS5); lia
        | apply (sh_apart_sub (p_pending_buf p) PBL S 5968 _ _ _ HAP HAS5); lia
        | apply (sh_apart_sub S 5968 (p_pending_buf p) PBL _ _ _ HAS5 HAP); lia
        | apply (sh_apart_sub (p_pending_buf p) PBL (p_pending_buf p) PBL _ _ _ HAP HAP); lia
        | apply (sh_apart_sub S 5968 (sp - 160) 160 _ _ _ HAS5 HAF); lia ].

(* U's st_read: a tree or bl_tree halfword through its cells fact *)
Local Ltac st_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = pb ?tt ?i =>
      match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
        eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
  end.

(* by the goal's shape: an access, a shadow read, a cell read, a pin, a shadow byte apart from a store, a bound *)
Local Ltac side_closer :=
  try solve [ lazymatch goal with
    | |- acc_in _ _ => symexF_acc
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 3 + 2147450880)) 1 = Some bs /\ _ => nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 1 + 2147450880)) 1 = Some bs /\ _ => rewrite div2_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 2 + 2147450880)) 1 = Some bs /\ _ => rewrite div4_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ _ _ = Some bs /\ _ => first [ nf; st_read | nf; symex_read_auto ]
    | |- getr ?rs ?r = zw _ =>
        first [ rewrite zw_u; reflexivity
              | match goal with H : getr rs r = zw _ |- _ =>
                  rewrite H; first [ reflexivity | f_equal; nf; lia
                                   | lazymatch goal with |- zw ?a = zw ?b =>
                                       lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                         apply bv_eq; vm_compute; reflexivity end end end ] end ]
    | |- _ / 2 ^ 3 + 2147450881 <= _ \/ _ => sepA
    | |- _ <= _ / 2 ^ 3 + 2147450880 \/ _ => sh_sep
    | |- context [_ / 2 ^ 3] => nf; first [ lia | div_lia0 ]
    | |- context [_ / 2 ^ 1] => nf; first [ lia | div_lia0 ]
    | |- context [_ / 2 ^ 2] => nf; first [ lia | div_lia0 ]
    | |- _ => first [ assumption
                    | rewrite zw_u; reflexivity
                    | nf; first [ assumption | lia
                                | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
                    | nf; symex_store_auto
                    | nf; symex_sok_auto
                    | nf; zc
                    | intros; nf; apply pb_range ]
    end ].

Local Ltac run fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBS in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs stCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (SendTree6a_1.stF ds t) F0' RNG
      (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* U's open_br, with the shadow facts (SHM) and every cell in rdn form (the read hook is sh_rd) *)
Local Ltac open_br HB HP HAG HAG0 :=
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
  unfold cell in C40, C16, C5936, C5940;
  let TDl := fresh "TDl" in let BLc := fresh "BLc" in let BLd := fresh "BLd" in
  pose proof (arrays_dl s6a_segs _ _ _ t Har) as TDl; pose proof (arrays_fc s6a_segs _ _ _ TB Har) as BLc;
  pose proof (arrays_dl s6a_segs _ _ _ TB Har) as BLd; cbn [toff tsize] in BLc, BLd;
  rewrite ?SendTree6u_1.tree_dl_set_bi_buf in TDl; rewrite ?SendTree6u_1.tree_fc_set_bi_buf in BLc;
  rewrite ?SendTree6u_1.tree_dl_set_bi_buf in BLd;
  try rewrite (P3 t) in TDl; try rewrite (P2 TB) in BLc; try rewrite (P3 TB) in BLd;
  cbn [tree_fc tree_dl] in BLc, BLd;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  clear Hsc Har;
  let Hmc' := fresh "Hmc'" in pose proof Hmc as Hmc';
  let HfS := fresh "HfS" in let HfP := fresh "HfP" in
  pose proof HCF as Hcf'; destruct Hcf' as (_ & _ & _ & HfS & HfP); unfold dsl_SIZE, ST_FRAME6a in HfS, HfP;
  let Htt2' := fresh "Htt2'" in pose proof Htt2 as Htt2';
  let BS := fresh "BS" in pose proof (SendTree6a_1.amem_bnd _ _ HAS5) as BS;
  let BP := fresh "BP" in pose proof (SendTree6a_1.amem_bnd _ _ HAP) as BP;
  let HSPH' := fresh "HSPH'" in pose proof HSPH as HSPH'; unfold HIGHMEM_LO, ST_FRAME6a in HSPH';
  let SH := fresh "SH" in pose proof (SHM_of _ (agree_GIF_GI _ _ HAG0 HAG)) as SH;
  let S1 := fresh "SH" in let S2 := fresh "SH" in destruct SH as (S1 & S2).

Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold SendTree6a_1.GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold SendTree6a_1.KREGSA; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A;
            first [ reflexivity | f_equal; lia
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] ]
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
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
Local Ltac sregs HR Hfr :=
  unfold SendTree6a_1.SHRA; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption | let A := fresh "A" in symex_reg HR r as A; rewrite A; reflexivity ]
  end.

Local Ltac sregsB HR Hfr :=
  unfold SendTree6a_1.SHRB; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption | let A := fresh "A" in symex_reg HR r as A; rewrite A; reflexivity ]
  end.

Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                           | apply SendTree6u_1.mod16_congr; lia
                           | apply SendTree6u_1.mod16_up; lia
                           | rewrite SendTree6u_1.land16_mod; first [apply SendTree6u_1.mod16_congr; lia | apply SendTree6u_1.mod16_up; lia]
                           | rewrite ?szwrap32_mod16, ?Z.mod_mod by lia;
                             first [apply SendTree6u_1.mod16_congr; lia | apply SendTree6u_1.mod16_up; lia] ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply SendTree6u_1.wrap16_id'; lia
                          | apply SendTree6u_1.land16_wrap16; first [apply SendTree6u_1.mod16_congr; lia | apply SendTree6u_1.mod16_up; lia]
                          | rewrite wrap16_mod'; first [apply SendTree6u_1.mod16_up; lia | apply SendTree6u_1.mod16_congr; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply SendTree6u_1.land16_range ].
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia | apply Z.mod_small; lia ].
Local Ltac bv_flush r HR :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  nf; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
Local Ltac bv_keep r HR :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  nf; repeat (rewrite (szwrap_small 32) by lia); lia.
(* the ASan forms: subw's shift amount is sign-extended (szwrap 32), so strip it before srl_eq64' *)
Local Ltac st_flushA :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ nf; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | nf; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | nf; vcongr] ]
  | lia
  | nf; rewrite ?(szwrap_small 32 (0 - ds_bi_valid _ + 16)) by lia; apply srl_eq64'; [vrange | vwrap | lia]
  | nf; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia ].
Local Ltac st_keep :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | nf; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | nf; vcongr]]
  | first [reflexivity | nf; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

Local Ltac site_fin Hms HR Hfr HB HP HAG tst tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [pure_fin HP | ag_tower HAG] ]
                 | tregs ]
      end
  end.

Local Ltac cnt_reg HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    rewrite ?SendTree6u_1.lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    vm_compute; reflexivity
  end.

Local Ltac hregs H := destruct H as ((K10 & K11 & K13 & K14 & K15 & K30 & K18 & K20 & K21 & K23 & K2) & P9 & P8 & P26 & P6 & P17 & P5).

Local Ltac jregs H := destruct H as ((K10 & K11 & K13 & K14 & K15 & K30 & K18 & K20 & K21 & K23 & K2) & P27 & P9 & P8 & P29 & P17 & P5).

(* the prologue and the epilogue also move sp *)
Definition CLOBP : list reg := 2%bv :: CLOBI.

(* U's br_fwdF: BR across stores outside the state and the pending buffer (the frame) *)
Local Ltac oth HFf :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold dsl_SIZE in *; lia | eapply sub_franges_mono; [exact HFf | lia | lia] ].
Local Ltac br_fwdF HB M HFf :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      br_fwdF HB M1 HFf;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          pose proof (BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a bs H1) as H2;
          specialize (H2 ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf)); clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.
(*           (    , proof only): br_fwdF with oth's side goals first under a keep list (stack bounds K1 K2, the frame's
   disjointness facts K3 K4), the sub_franges goal by sub_franges_mono first, then oth's alternatives as the fallback *)
Local Ltac oth2 HFf K1 K2 K3 K4 :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ (unfold dsl_SIZE; clear - K1 K2 K3 K4; lia)
        | (eapply sub_franges_mono; [exact HFf | clear - K1 K2; lia | clear - K1 K2; lia])
        | lia | unfold dsl_SIZE in *; lia | eapply sub_franges_mono; [exact HFf | lia | lia] ].
Local Ltac br_fwdF2 HB M HFf K1 K2 K3 K4 :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      br_fwdF2 HB M1 HFf K1 K2 K3 K4;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          pose proof (BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a bs H1) as H2;
          specialize (H2 ltac:(oth2 HFf K1 K2 K3 K4) ltac:(oth2 HFf K1 K2 K3 K4) ltac:(oth2 HFf K1 K2 K3 K4)
                         ltac:(oth2 HFf K1 K2 K3 K4) ltac:(oth2 HFf K1 K2 K3 K4)); clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.
Local Ltac agF_tower :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold SendTree6a_1.GIF;
              apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia ]);
  apply agree_out_refl.

Let HB0 : BRm mem ds := SendTree6a_1.sta_br _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSB : shbase_ok s6a_segs mem := SendTree6a_1.sta_SB _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSS : shz0 s6a_segs mem S dsl_SIZE := SendTree6a_1.sta_SS _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hret : ret_ok ra := SendTree6a_1.sta_ret _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := SendTree6a_1.sta_binv _ _ _ _ _ _ _ _ _ _ _ _ HH.

Lemma PURE0 : PURE ds.
Proof.
  pose proof HB0 as HB. destruct HB as (_ & _ & Hlens & _ & Hplen & _).
  unfold SendTree6a_1.PURE. split; [exact Hbinv|]. split; [intros; reflexivity|]. split; [intros; reflexivity|].
  split; [exact Hplen | exact Hlens].
Qed.

(*           (    , proof only;            's ring-first frame tactic, BuildTree6_1p frame_cells_o_h, credit            ):
   the prologue's FRMS sentences (11.5 / 11.1 s u with E1 BuildTreeLib's frame_cells): the same-cell test b = a by ring first,
   then the write-other case, then the original lia same case; each lia first over the two stack bounds alone, the
   full-context lia as the fallback (a goal the old order closes, this one closes). *)
Local Ltac flia_h2 H1 H2 := first [ (clear - H1 H2; lia) | lia ].
Local Ltac frame_cells_o_h2 H1 H2 :=
  repeat (first [ apply cell_write_same_at; [ring | flia_h2 H1 H2 | cbn; flia_h2 H1 H2]
                | apply cell_write_other;
                  [ | flia_h2 H1 H2 | cbn; flia_h2 H1 H2 | flia_h2 H1 H2
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; flia_h2 H1 H2
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; flia_h2 H1 H2 ]
                | apply cell_write_same_at; [lia | lia | cbn; lia] ]);
  try assumption.

Definition cnts0 : Z * Z := if L 0 =? 0 then (138, 3) else (7, 4).

(* ---- the prologue: the frame (ra, s0 - s11 and six spills), the shadow base, L 0 behind its shadow check, the
   loop's registers; to the loop head (+0xfc) with n = 0, pl = -1, c = L 0, k = 0, (mx, mn) = cnts0 ---- *)
Lemma pro_blkA : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw T -> getr regs 12 = zw mc -> getr regs 2 = zw sp ->
  exists R m1,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_send_tree) : word) mem s6a_rom)
           (mkst R ((waddr! (AddrA.f_send_tree + 0xfc)) : word) m1 s6a_rom)
    /\ CI m1 m1 ds /\ agree_out GIF mem m1 /\ FRMS m1 regs
    /\ HREGSA R 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0)
    /\ (forall r : reg, reg_in r CLOBP = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P11 P12 P2.
  pose proof PURE0 as HP0. pose proof HB0 as HB.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  pose proof (arrays_dl s6a_segs _ _ _ t Har) as TDl.
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP). unfold mapped, ST_FRAME6a in Hmapf, Hk, HsubF, HdS, HdP.
  unfold dsl_SIZE in HdS.
  pose proof (SendTree6a_1.amem_bnd _ _ HAS5) as BS.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, ST_FRAME6a in HSPH'.
  pose proof Htt2 as Htt2'. pose proof Hmc as Hmc'.
  assert (HSS' : shz0 s6a_segs mem S 5968) by exact HSS.
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + AddrA.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrA.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + AddrA.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof (Hdl 0 ltac:(lia)) as V0.
  assert (E0 : pb (tree_dl ds t) 0 = L 0) by (unfold Len; apply pb_small; exact V0).
  pose proof (u64_range (getr regs 1)) as U1.
  pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19.
  pose proof (u64_range (getr regs 20)) as U20. pose proof (u64_range (getr regs 21)) as U21.
  pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24. pose proof (u64_range (getr regs 25)) as U25.
  pose proof (u64_range (getr regs 26)) as U26. pose proof (u64_range (getr regs 27)) as U27.
  assert (P2' : getr regs 2 = zw (SP + 160)) by (rewrite P2; f_equal; lia).
  unfold cnts0.
  destruct (Z.eqb_spec (L 0) 0) as [CZ|CZ]; cbn [fst snd].
  - Time run 80%nat [false; false; true] [RVal (ELit AddrA.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EApp1 0 (ELit 0))]
        [(10, EVar 32); (11, EVar 36); (12, EVar 37); (2, EAdd (EVar 45) (ELit 160));
         (1, EVar 48); (8, EVar 49); (9, EVar 50); (18, EVar 51); (19, EVar 52); (20, EVar 53); (21, EVar 54);
         (22, EVar 55); (23, EVar 56); (24, EVar 57); (25, EVar 58); (26, EVar 59); (27, EVar 60)]
        [S; PB; 0; 0; T; mc; 0; 0; 0; 0; 0; 0; 0; SP; 0; 0;
         bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9);
         bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20);
         bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23);
         bv_unsigned (getr regs 24); bv_unsigned (getr regs 25); bv_unsigned (getr regs 26);
         bv_unsigned (getr regs 27)].
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    lazymatch type of Hms with
    | mstepsF _ _ _ (mkst ?R _ ?M _) =>
        br_fwdF2 HB M HsubF HSPH' HSP47 HdS HdP;
        lazymatch goal with
        | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
            exists R, M; split; [exact Hms|]; clear Hms;
            split; [ split; [exact HB2 | split; [exact HP0 | apply agree_out_refl]] |]
        end
    end.
    split; [agF_tower|].
    split.
    { unfold SendTree6a_1.FRMS; repeat split.
      (*                 FRMS's 19 cells one sentence each, last first (19 goals, counted by the a5p1      ) *)
      19: frame_cells_o_h2 HSPH' HSP47.
      18: frame_cells_o_h2 HSPH' HSP47.
      17: frame_cells_o_h2 HSPH' HSP47.
      16: frame_cells_o_h2 HSPH' HSP47.
      15: frame_cells_o_h2 HSPH' HSP47.
      14: frame_cells_o_h2 HSPH' HSP47.
      13: frame_cells_o_h2 HSPH' HSP47.
      12: frame_cells_o_h2 HSPH' HSP47.
      11: frame_cells_o_h2 HSPH' HSP47.
      10: frame_cells_o_h2 HSPH' HSP47.
      9: frame_cells_o_h2 HSPH' HSP47.
      8: frame_cells_o_h2 HSPH' HSP47.
      7: frame_cells_o_h2 HSPH' HSP47.
      6: frame_cells_o_h2 HSPH' HSP47.
      5: frame_cells_o_h2 HSPH' HSP47.
      4: frame_cells_o_h2 HSPH' HSP47.
      3: frame_cells_o_h2 HSPH' HSP47.
      2: frame_cells_o_h2 HSPH' HSP47.
      1: frame_cells_o_h2 HSPH' HSP47. }
    split; [unfold SendTree6a_1.HREGSA; split; [kregs HR Hfr|]; regs_of HR Hfr | fr_weak Hfr].
    all: (let A := fresh "A" in symex_reg HR (5%bv : reg) as A; rewrite A; nf; rewrite ?E0, ?CZ;
          vm_compute; reflexivity).
  - Time run 80%nat [false; false; false] [RVal (ELit AddrA.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EApp1 0 (ELit 0))]
        [(10, EVar 32); (11, EVar 36); (12, EVar 37); (2, EAdd (EVar 45) (ELit 160));
         (1, EVar 48); (8, EVar 49); (9, EVar 50); (18, EVar 51); (19, EVar 52); (20, EVar 53); (21, EVar 54);
         (22, EVar 55); (23, EVar 56); (24, EVar 57); (25, EVar 58); (26, EVar 59); (27, EVar 60)]
        [S; PB; 0; 0; T; mc; 0; 0; 0; 0; 0; 0; 0; SP; 0; 0;
         bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9);
         bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20);
         bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23);
         bv_unsigned (getr regs 24); bv_unsigned (getr regs 25); bv_unsigned (getr regs 26);
         bv_unsigned (getr regs 27)].
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    lazymatch type of Hms with
    | mstepsF _ _ _ (mkst ?R _ ?M _) =>
        br_fwdF2 HB M HsubF HSPH' HSP47 HdS HdP;
        lazymatch goal with
        | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
            exists R, M; split; [exact Hms|]; clear Hms;
            split; [ split; [exact HB2 | split; [exact HP0 | apply agree_out_refl]] |]
        end
    end.
    split; [agF_tower|].
    split.
    { unfold SendTree6a_1.FRMS; repeat split.
      (*                 FRMS's 19 cells one sentence each, last first (19 goals, counted by the a5p1      ) *)
      19: frame_cells_o_h2 HSPH' HSP47.
      18: frame_cells_o_h2 HSPH' HSP47.
      17: frame_cells_o_h2 HSPH' HSP47.
      16: frame_cells_o_h2 HSPH' HSP47.
      15: frame_cells_o_h2 HSPH' HSP47.
      14: frame_cells_o_h2 HSPH' HSP47.
      13: frame_cells_o_h2 HSPH' HSP47.
      12: frame_cells_o_h2 HSPH' HSP47.
      11: frame_cells_o_h2 HSPH' HSP47.
      10: frame_cells_o_h2 HSPH' HSP47.
      9: frame_cells_o_h2 HSPH' HSP47.
      8: frame_cells_o_h2 HSPH' HSP47.
      7: frame_cells_o_h2 HSPH' HSP47.
      6: frame_cells_o_h2 HSPH' HSP47.
      5: frame_cells_o_h2 HSPH' HSP47.
      4: frame_cells_o_h2 HSPH' HSP47.
      3: frame_cells_o_h2 HSPH' HSP47.
      2: frame_cells_o_h2 HSPH' HSP47.
      1: frame_cells_o_h2 HSPH' HSP47. }
    split; [unfold SendTree6a_1.HREGSA; split; [kregs HR Hfr|]; regs_of HR Hfr | fr_weak Hfr].
    all: (let A := fresh "A" in symex_reg HR (5%bv : reg) as A; rewrite A; nf; rewrite ?E0; f_equal;
          destruct (Z.ltb_spec 0 (L 0)); unfold Len in *; lia).
Qed.

Local Ltac csave HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; first [apply zw_u | f_equal; lia] end.

(* ---- the latch's exit (+0xf0, n + 1 = mc + 1) and the epilogue: the thirteen saves reloaded, ret ---- *)
Lemma latch_xA : forall regs m regs0 n pl' nl k' mx' mn',
  JREGSA regs n pl' nl k' mx' mn' -> FRMS m regs0 -> getr regs0 1 = ra -> n + 1 = mc + 1 ->
  0 <= nl < 65536 -> 0 <= k' < 200 -> 0 <= mx' < 200 -> 0 <= mn' < 10 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_send_tree + 0xf0)) : word) m s6a_rom) (mkst R ra m s6a_rom)
    /\ getr R 1 = ra /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18
    /\ getr R 19 = getr regs0 19 /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21
    /\ getr R 22 = getr regs0 22 /\ getr R 23 = getr regs0 23 /\ getr R 24 = getr regs0 24
    /\ getr R 25 = getr regs0 25 /\ getr R 26 = getr regs0 26 /\ getr R 27 = getr regs0 27
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r CLOBP = false -> getr R r = getr regs r).
Proof.
  intros regs m regs0 n pl' nl k' mx' mn' HJ HF P1 Hne Hnl Hk Hmx Hmn. jregs HJ.
  destruct HF as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27 & _).
  rewrite P1 in F1.
  unfold cell in F1, F8, F9, F18, F19, F20, F21, F22, F23, F24, F25, F26, F27.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hmc as Hmc'.
  pose proof Htt2 as Htt2'. pose proof HSPH as HSPH'. unfold HIGHMEM_LO, ST_FRAME6a in HSPH'.
  pose proof (u64_range ra) as U1.
  pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  pose proof (u64_range (getr regs0 20)) as U20. pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25.
  pose proof (u64_range (getr regs0 26)) as U26. pose proof (u64_range (getr regs0 27)) as U27.
  Time run 40%nat [true]
      [RVal (EVar 48); RVal (EVar 49); RVal (EVar 50); RVal (EVar 51); RVal (EVar 52); RVal (EVar 53); RVal (EVar 54);
       RVal (EVar 55); RVal (EVar 56); RVal (EVar 57); RVal (EVar 58); RVal (EVar 59); RVal (EVar 60)]
      (KP ++ [(9, EAdd (EVar 38) (ELit 1)); (8, EVar 40); (29, EVar 41); (17, EVar 43); (5, EVar 44)])
      [S; 0; 0; 0; T; mc; n; 0; nl; k'; 0; mx'; mn'; SP; 0; 0;
       bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9);
       bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20);
       bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23);
       bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26);
       bv_unsigned (getr regs0 27)].
  all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      (* ret masks bit 0: ret_ok says that leaves ra *)
      let ER := fresh "ER" in
      assert (ER : zw (Z.land (bv_unsigned ra) (-2)) = ra)
        by (transitivity (v_jalr ra 0); [unfold v_jalr, jalr_tgtZ; rewrite Z.add_0_r; reflexivity | exact Hret]);
      exists R; split; [rewrite <- ER; exact Hms|]; clear Hms;
      repeat split; first [ fr_weak Hfr | csave HR ]
  end.
Qed.

End Walk.
End FXG.
