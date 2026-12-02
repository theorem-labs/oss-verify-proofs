(* AU port of the 11-15 text D17b/Both/D6A/SendTree6a_6.v (md5         ): module paths and names by the port rules;
   image literals by AddrAU name (             x1). Proof using pins: 13. Speed edits are proof only; closed types
   compared with the pre-speed text. *)
(* RETARGET     (                               ,                         ): R1 x1 : the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                                 ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                2 border Require(s) re-pointed at the twin's D17b/ texts, 19 line(s) changed; nothing else differs *)
(*        (seat of the Both/ layer): send_tree's walk on the both image, part 6, made by                          from the ASan text and the path tool's EVENTS files. What the both code changes (both-patched.dis l.135378-       for the prologue, l.135452-       and l.136694-       for the exit): the frame is 192 bytes with eleven spills (the kit's FRMS); the prologue tests T's 2-alignment and max_code >= 0 and stores S mod 8 (0 by the contract's UBT, ubt_S8); the latch's exit reads max_code from its frame cell (SP + 72). No contract is changed. The other comments are the ASan text's. *)
(* reloc14 3e897dc1705eb8de095d9c225dabd948 *)
(* assembled by                *)
(* unit-d            (ASan trees.c): send_tree on the dsl ASan image, part 6.
   r1 (unit-d, S17): the shadow base's GOT slot / variable through AddrA's names (the same numerals at set 16), not
   typed. REPLACE on cbbddd8f. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import CompressBlk6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require SendTree6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrAlign6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SendTree6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.   (*                           's open-assert closers, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SendTree6a_6h.   (*                   helper split: pro_blkA_z by pro_blkA_z_h *)
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the sites' stops (see part 1's header) *)
(*       , the both image: the cut points f + 0x13c (loop head), 0x128 (latch), 0x1a4 (emit), 0x1e8 (repeat loop),
   0x3c0 (behind its send), 0x47c (emit cases), 0x9bc (REP_3_6), 0xb70 (behind its code), 0x494 (REPZ), 0xd38 /
   0xe98 (behind REPZ_3_10's / REPZ_11_138's code), 0xfd8 (the next counts) *)
Definition stCA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [(0%nat, 65536); (1%nat, 65536); (2%nat, 65536)] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x13c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x128)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x1a4));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x1e8)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x3c0)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x47c));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x9bc)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xb70)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x494));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xd38)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xe98)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xfd8))] [].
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
Local Abbreviation SP := (sp - 192).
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
Let HRI : rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) := SendTree6a_1.sta_RI _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - ST_FRAME6a) ST_FRAME6a := SendTree6a_1.sta_RF _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := SendTree6a_1.sta_RS _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) := SendTree6a_1.sta_RSs _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRP : rng RNG PB PBL := SendTree6a_1.sta_RP _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRPs : rng RNG (shadow_of PB) (Z.of_nat (nshz PB PBL)) := SendTree6a_1.sta_RPs _ _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation PURE := (SendTree6a_1.PURE PBL ds).
Local Abbreviation GI := (SendTree6a_1.GI S p PBL).
Local Abbreviation GIF := (SendTree6a_1.GIF S p PBL sp).
Local Abbreviation CI := (SendTree6a_1.CI F mem0 S p PBL ds).
Local Abbreviation FRMS := (SendTree6a_1.FRMS S sp t mc).
Local Abbreviation KREGSA := (SendTree6a_1.KREGSA S sp).
Local Abbreviation HREGSA := (SendTree6a_1.HREGSA S sp).
Local Abbreviation DREGSA := (SendTree6a_1.DREGSA S sp).
Local Abbreviation E2REGSA := (SendTree6a_1.E2REGSA S sp).
Local Abbreviation RREGSA := (SendTree6a_1.RREGSA S sp).
Local Abbreviation RBREGSA := (SendTree6a_1.RBREGSA S sp).
Local Abbreviation R6REGSA := (SendTree6a_1.R6REGSA S sp).
Local Abbreviation R6BREGSA := (SendTree6a_1.R6BREGSA S sp).
Local Abbreviation ZREGSA := (SendTree6a_1.ZREGSA S sp).
Local Abbreviation Z3REGSA := (SendTree6a_1.Z3REGSA S sp).
Local Abbreviation GREGSA := (SendTree6a_1.GREGSA S sp).
Local Abbreviation JREGSA := (SendTree6a_1.JREGSA S sp).
Local Abbreviation CLOBI := SendTree6a_1.CLOBI.
Local Abbreviation KP := (SendTree6a_1.KP).
Local Abbreviation SHP := (SendTree6a_1.SHP).
Local Abbreviation stF := (SendTree6a_1.stF ds t).
Local Abbreviation SHM_of := (SendTree6a_1.SHM_of F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation agree_GIF_GI := (SendTree6a_1.agree_GIF_GI F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation PURE_send := (SendTree6a_1.PURE_send PBL ds).
Local Abbreviation Htt2 := (SendTree6a_1.Htt2 F mem0 mem S p PBL ds ra sp t mc RNG HH).

(* the footprint: each object, and each object's shadow in the division form the checks compute *)
Lemma HRF' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 192) 192.
Proof using HRF. exact HRF. Qed.
Lemma HRS' : rng RNG S 5968.
Proof using HRS. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HLb HRSs. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRSs]. Qed.
Lemma HRPd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HLb HPBL HRPs. pose proof HLb as (_ & HPB & _). apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRPs]. Qed.
Lemma HAS5 : amem_rng S 5968.
Proof using HAS. exact HAS. Qed.
Lemma HAF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (sp - 192) 192.
Proof using HSP47 HSPH. pose proof HSPH. pose proof HSP47. unfold amem_rng, SHB, HIGHMEM_LO, ST_FRAME6a in *. lia. Qed.
Lemma div2_as_div8 : forall X, X / 2 ^ 1 = (X * 4) / 2 ^ 3.
Proof using . intros X. change (2 ^ 1) with 2. change (2 ^ 3) with (2 * 4). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.
Lemma div4_as_div8 : forall X, X / 2 ^ 2 = (X * 2) / 2 ^ 3.
Proof using . intros X. change (2 ^ 2) with 4. change (2 ^ 3) with (4 * 2). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.

Local Ltac nf := cbn [SendTree6a_1.stF].
(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations
   (w55 Ltac profile: 72 percent of InitBlk6a's run-320 sentence was that tactic generalizing every division in the
   context). The 11-15 tactics stay as the fallback of each first [..]. *)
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
  (*           one-pass form (      ): same context as the             repeat form, one scan *)
  let rec go := match goal with
                | H : ?T |- _ =>
                    lazymatch type of T with Prop => idtac end;
                    tryif is_arithZ T then (revert H; go; intro H) else (clear H; go)
                | _ => idtac
                end in go.
Local Ltac keep_fc :=
  (* one pass: keep only arithmetic facts and cell facts for frame_cells' lia calls (proof only) *)
  let rec go := match goal with
                | H : ?T |- _ =>
                    lazymatch type of T with Prop => idtac end;
                    tryif first [ is_arithZ T
                                | lazymatch T with context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ _ _ _ _] => idtac end ]
                    then (revert H; go; intro H) else (clear H; go)
                | _ => idtac
                end in go.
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
        | apply (sh_apart_sub S 5968 (sp - 192) 192 _ _ _ HAS5 HAF); lia ].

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
(*                    (proof only): the symexF open-assert block below is copied WORD FOR WORD from the placed AU
   D17b/DUAU/Tr2/D6A/InitBlk6a.v (         , =            's ASan InitBlk6a ed.2 block); run_open / scm are this
   text's own run with symexF_open and the match run puts after symexF. *)
(*             (     /     , proof only;                   /       ): the OPEN-ASSERT split for E1/SymEx2F's symexF,
   as       's                  (placed) does it for SymEx2Tac's symex. symexF_open = SymEx2F.symexF WORD FOR WORD with
   its six side-condition asserts LEFT OPEN as goals 1-6 (scs, pins, vb, fb, rg, acc) and the main branch (symexF_sound,
   R HR Hfr Hms) finished in the same sentence. Asserts 1-5 are SymEx2's scs_denot / pins_ok / vb_goals / fb_goals /
   rg_goals, so L1SymSplitE1's l1sx_ob_* (= symexF's branch tactics word for word) close them; obF_acc = symexF's acc
   branch word for word. run_open = this text's run with symexF_open; scm = the match run puts after symexF, applied to
   each assert's leftover goals in the same context symexF would. *)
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
Local Ltac obF_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obF_acc_pre :=   (*                     obF_acc up to its per-goal `try symexF_acc` *)
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_open fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBS in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs stCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (SendTree6a_1.stF ds t) F0' RNG
      (mkst regs pc m s6a_rom) R HR Hfr Hms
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
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.tree_dl_set_bi_buf in TDl; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.tree_fc_set_bi_buf in BLc;
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.tree_dl_set_bi_buf in BLd;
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
                           | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_congr; lia
                           | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_up; lia
                           | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.land16_mod; first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_congr; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_up; lia]
                           | rewrite ?szwrap32_mod16, ?Z.mod_mod by lia;
                             first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_congr; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_up; lia] ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.wrap16_id'; lia
                          | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.land16_wrap16; first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_congr; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_up; lia]
                          | rewrite wrap16_mod'; first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_up; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_congr; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.land16_range ].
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
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    vm_compute; reflexivity
  end.

Local Ltac hregs H := destruct H as ((K11 & K13 & K14 & K15 & K20 & K23 & K27 & K2) & P9 & P26 & P31 & P30 & P17 & P6).

Local Ltac jregs H := destruct H as ((K11 & K13 & K14 & K15 & K20 & K23 & K27 & K2) & P21 & P9 & P26 & P7 & P17 & P6).

(*       , the both image: UBSan's checks leave side goals the ASan text's closer does not know: the shift bound of
   a send (U's srl_check0u), a pointer's sign and wrap (0 < pending_buf: the contract's UBT, through HUB) *)
(* round 3: a count's bits are sent as (count + 65536 - c) mod 2 ^ 16: the wrap is taken off first *)
Local Ltac ub_mod16 :=
  repeat match goal with |- context [?a mod 2 ^ 16] =>
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod16_up a (a - 65536)) by lia; rewrite (Z.mod_small (a - 65536)) by lia end.
Local Ltac ub_side :=
  try (open_ubt HUB);
  solve [ assumption
        | nf; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.srl_check0u; lia
        | nf; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.srl_check0u by lia; zcond_close
        | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
        | nf; zcond_close
        | lia
        | nf; ub_mod16; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.srl_check0u; lia
        | nf; ub_mod16; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.srl_check0u by lia; zcond_close ].
Local Ltac ub_close := try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => ub_side end).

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
(* the twin's faster form: each side goal first in the frame facts alone, then the old alternatives *)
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
Proof using HB0 Hbinv.
  pose proof HB0 as HB. destruct HB as (_ & _ & Hlens & _ & Hplen & _).
  unfold SendTree6a_1.PURE. split; [exact Hbinv|]. split; [intros; reflexivity|]. split; [intros; reflexivity|].
  split; [exact Hplen | exact Hlens].
Qed.

Definition cnts0 : Z * Z := if L 0 =? 0 then (138, 3) else (7, 4).

(* ---- the prologue: the frame (ra, s0 - s11 and eleven spills), T's alignment and max_code's sign tested, the
   shadow base, L 0 behind its shadow check, the loop's registers; to the loop head (f + 0x13c) with n = 0,
   pl = -1, c = L 0, k = 0, (mx, mn) = cnts0 ---- *)
Lemma pro_blkA_z : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp ->
  L 0 = 0 -> exists R m1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x13c)) : word) m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m1 ds /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m1 /\ FRMS m1 regs
    /\ HREGSA R 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBP = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAS HB0 HCF HLb HPBL HRF HRI HRS HRSs HSB HSP47 HSPH HSS HUB Hbinv Hdl Hmc.
  intros; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SendTree6a_6h.pro_blkA_z_h; eassumption.
Qed.

(* frame_cells for the 24 frame cells, proof only: the past-store step first, its side lias over the two sp bounds alone;
   the bounds come in as arguments (a file-level Ltac cannot name a proof hypothesis) *)
Local Ltac fc_bnd B1 B2 := first [ (clear - B1 B2; lia) | lia ].
Local Ltac fcell B1 B2 :=
  repeat (first [ apply cell_write_other;
                  [ | fc_bnd B1 B2 | cbn; fc_bnd B1 B2 | fc_bnd B1 B2
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; fc_bnd B1 B2
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; fc_bnd B1 B2 ]
                | apply cell_write_same_at; [fc_bnd B1 B2 | fc_bnd B1 B2 | cbn; fc_bnd B1 B2] ]);
  try assumption.

(* agF_tower with its side lias over the two sp bounds first (proof only; the plain lia as fallback) *)
Local Ltac agF2 B1 B2 :=
  repeat (apply agree_out_wbytes;
          [ | fc_bnd B1 B2 | rewrite ?length_Z_to_le_bytes; cbn; fc_bnd B1 B2
            | rewrite ?length_Z_to_le_bytes; unfold SendTree6a_1.GIF;
              apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; fc_bnd B1 B2 ]);
  apply agree_out_refl.

(* the prologue's frame: its 24 stores (in the order the run makes them, over any base memory) give FRMS; a Section lemma
   cut out of pro_blkA_nz's run proof (proof only), one cell per sentence *)
Lemma pro_blkA_frms : forall m0 regs0,
  FRMS
    (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes m0 (zw (SP + 184)) (Z_to_le_bytes 8 (bv_unsigned (getr regs0 1)))) (zw (SP + 176)) (Z_to_le_bytes 8 (bv_unsigned (getr regs0 8)))) (zw (SP + 168)) (Z_to_le_bytes 8 (bv_unsigned (getr regs0 9)))) (zw (SP + 160)) (Z_to_le_bytes 8 (bv_unsigned (getr regs0 18)))) (zw (SP + 152)) (Z_to_le_bytes 8 (bv_unsigned (getr regs0 19)))) (zw (SP + 144)) (Z_to_le_bytes 8 (bv_unsigned (getr regs0 20)))) (zw (SP + 136)) (Z_to_le_bytes 8 (bv_unsigned (getr regs0 21)))) (zw (SP + 128)) (Z_to_le_bytes 8 (bv_unsigned (getr regs0 22)))) (zw (SP + 120)) (Z_to_le_bytes 8 (bv_unsigned (getr regs0 23)))) (zw (SP + 112)) (Z_to_le_bytes 8 (bv_unsigned (getr regs0 24)))) (zw (SP + 104)) (Z_to_le_bytes 8 (bv_unsigned (getr regs0 25)))) (zw (SP + 96)) (Z_to_le_bytes 8 (bv_unsigned (getr regs0 26)))) (zw (SP + 88)) (Z_to_le_bytes 8 (bv_unsigned (getr regs0 27)))) (zw (SP + 72)) (Z_to_le_bytes 8 mc)) (zw (SP + 80)) (Z_to_le_bytes 8 T)) (zw (SP + 40)) (Z_to_le_bytes 8 (S + 2812))) (zw (SP + 48)) (Z_to_le_bytes 8 65535)) (zw (SP + 56)) (Z_to_le_bytes 8 0)) (zw (SP + 64)) (Z_to_le_bytes 8 (S + 2748))) (zw (SP + 32)) (Z_to_le_bytes 8 (S + 2814))) (zw (SP + 16)) (Z_to_le_bytes 8 (S + 2820))) (zw (SP + 8)) (Z_to_le_bytes 8 (S + 2822))) (zw (SP + 24)) (Z_to_le_bytes 8 (S + 2816))) (zw SP) (Z_to_le_bytes 8 (S + 2818)))
    regs0.
Proof using HSP47 HSPH.
  intros m0 regs0. pose proof HSPH as HSPH'. unfold HIGHMEM_LO, ST_FRAME6a in HSPH'.
  unfold SendTree6a_1.FRMS; repeat split.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
  1: fcell HSPH' HSP47.
Qed.

Lemma pro_blkA_nz : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp ->
  L 0 <> 0 -> exists R m1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x13c)) : word) m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m1 ds /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m1 /\ FRMS m1 regs
    /\ HREGSA R 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBP = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAS HB0 HCF HLb HPBL HRF HRI HRS HRSs HSB HSP47 HSPH HSS HUB Hbinv Hdl Hmc.
  intros regs P10 P11 P12 P2 CC0.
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
  (*       , the both image: the prologue tests T's 2-alignment (l.135394-      ) and stores S mod 8 in the
     frame (l.135429-      ) *)
  assert (HS8 : S mod 8 = 0) by exact (ubt_S8 _ _ HUB).
  assert (HS8p : S mod 2 ^ 3 = 0) by exact HS8.
  assert (HT2 : T mod 2 = 0)
    by (pose proof Htt2 as (_ & _ & Ht2 & _); exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.mod2_of_mod8 _ _ HS8 Ht2)).
  assert (HSl : Z.land S 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HS8).
  assert (HTl : Z.land T 1 = 0) by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; exact HT2).
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof (Hdl 0 ltac:(lia)) as V0.
  assert (E0 : pb (tree_dl ds t) 0 = L 0) by (unfold Len; apply pb_small; exact V0).
  pose proof (u64_range (getr regs 1)) as U1.
  pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19.
  pose proof (u64_range (getr regs 20)) as U20. pose proof (u64_range (getr regs 21)) as U21.
  pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24. pose proof (u64_range (getr regs 25)) as U25.
  pose proof (u64_range (getr regs 26)) as U26. pose proof (u64_range (getr regs 27)) as U27.
  assert (P2' : getr regs 2 = zw (SP + 192)) by (rewrite P2; f_equal; lia).
  unfold cnts0.
  destruct (Z.eqb_spec (L 0) 0) as [CZ|CZ]; cbn [fst snd].
  - exfalso; keep_arith; lia.
  - run_open 100%nat [true; true; true; false]
        [RVal (ELit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EApp1 0 (ELit 0))]
        [(10, EVar 32); (11, EVar 36); (12, EVar 37); (2, EAdd (EVar 45) (ELit 192));
         (1, EVar 48); (8, EVar 49); (9, EVar 50); (18, EVar 51); (19, EVar 52); (20, EVar 53); (21, EVar 54);
         (22, EVar 55); (23, EVar 56); (24, EVar 57); (25, EVar 58); (26, EVar 59); (27, EVar 60)]
        [S; PB; 0; 0; T; mc; 0; 0; 0; 0; 0; 0; 0; SP; 0; 0;
         bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9);
         bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20);
         bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23);
         bv_unsigned (getr regs 24); bv_unsigned (getr regs 25); bv_unsigned (getr regs 26);
         bv_unsigned (getr regs 27)].
    6: obF_acc_pre.
    36: (try symexF_acc; scm). 35: (try symexF_acc; scm). 34: (try symexF_acc; scm). 33: (try symexF_acc; scm).
    32: (try symexF_acc; scm). 31: (try symexF_acc; scm). 30: (try symexF_acc; scm). 29: (try symexF_acc; scm).
    28: (try symexF_acc; scm). 27: (try symexF_acc; scm). 26: (try symexF_acc; scm). 25: (try symexF_acc; scm).
    24: (try symexF_acc; scm). 23: (try symexF_acc; scm). 22: (try symexF_acc; scm). 21: (try symexF_acc; scm).
    20: (try symexF_acc; scm). 19: (try symexF_acc; scm). 18: (try symexF_acc; scm). 17: (try symexF_acc; scm).
    16: (try symexF_acc; scm). 15: (try symexF_acc; scm). 14: (try symexF_acc; scm). 13: (try symexF_acc; scm).
    12: (try symexF_acc; scm). 11: (try symexF_acc; scm). 10: (try symexF_acc; scm). 9: (try symexF_acc; scm).
    8: (try symexF_acc; scm). 7: (try symexF_acc; scm). 6: (try symexF_acc; scm).
    5: L1SymSplitE1.l1sx_cut_sok. 32: (L1SymSplitE1.l1sx_go; scm).
    31: (L1SymSplitE1.l1sx_go; scm). 30: (L1SymSplitE1.l1sx_go; scm). 29: (L1SymSplitE1.l1sx_go; scm).
    28: (L1SymSplitE1.l1sx_go; scm). 27: (L1SymSplitE1.l1sx_go; scm). 26: (L1SymSplitE1.l1sx_go; scm).
    25: (L1SymSplitE1.l1sx_go; scm). 24: (L1SymSplitE1.l1sx_go; scm). 23: (L1SymSplitE1.l1sx_go; scm).
    22: (L1SymSplitE1.l1sx_go; scm). 21: (L1SymSplitE1.l1sx_go; scm). 20: (L1SymSplitE1.l1sx_go; scm).
    19: (L1SymSplitE1.l1sx_go; scm). 18: (L1SymSplitE1.l1sx_go; scm). 17: (L1SymSplitE1.l1sx_go; scm).
    16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm). 14: (L1SymSplitE1.l1sx_go; scm).
    13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm).
    10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm).
    7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm).
    4: L1SymSplitE1.l1sx_cut_fb. 6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm).
    4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_ob_vb; scm). 2: (L1SymSplitE1.l1sx_ob_pins; scm).
    1: (L1SymSplitE1.l1sx_ob_sc; scm).
    all: ub_close. all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    lazymatch type of Hms with
    | mstepsF _ _ _ (mkst ?R _ ?M _) =>
        br_fwdF2 HB M HsubF HSPH' HSP47 HdS HdP;
        lazymatch goal with
        | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
            exists R, M; split; [exact Hms|]; clear Hms;
            split; [ split; [exact HB2 | split; [exact HP0 | apply agree_out_refl]] |]
        end
    end.
    split; [agF2 HSPH' HSP47|].
    split.
    { rewrite ?HSl, ?HS8, ?HS8p. exact (pro_blkA_frms _ regs). }
    split; [unfold SendTree6a_1.HREGSA; split; [kregs HR Hfr|]; regs_of HR Hfr | fr_weak Hfr].
    all: (let A := fresh "A" in symex_reg HR (6%bv : reg) as A; rewrite A; nf; rewrite ?E0; f_equal;
          destruct (Z.ltb_spec 0 (L 0)); unfold Len in *; lia).
Qed.

Lemma pro_blkA : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp ->
  exists R m1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x13c)) : word) m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m1 ds /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m1 /\ FRMS m1 regs
    /\ HREGSA R 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBP = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAS HB0 HCF HLb HPBL HRF HRI HRS HRSs HSB HSP47 HSPH HSS HUB Hbinv Hdl Hmc.
  intros regs P10 P11 P12 P2.
  destruct (Z.eq_dec (L 0) 0) as [C|C]; [exact (pro_blkA_z regs P10 P11 P12 P2 C) | exact (pro_blkA_nz regs P10 P11 P12 P2 C)].
Qed.

Local Ltac csave HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; first [apply zw_u | f_equal; lia] end.

(* ---- the latch's exit (f + 0x128, n + 1 = mc + 1; max_code is read from its frame cell) and the epilogue: the
   thirteen saves reloaded, ret ---- *)
Lemma latch_xA : forall regs m regs0 n pl' nl k' mx' mn',
  JREGSA regs n pl' nl k' mx' mn' -> FRMS m regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 1 = ra -> n + 1 = mc + 1 ->
  0 <= nl < 65536 -> 0 <= k' < 200 -> 0 <= mx' < 200 -> 0 <= mn' < 10 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x128)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ra /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 9 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 18
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 19 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 20 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 21
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 22 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 23 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 24
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 25 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 26 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 27
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBP = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb HRF HSP47 HSPH Hmc Hret.
  intros regs m regs0 n pl' nl k' mx' mn' HJ HF P1 Hne Hnl Hk Hmx Hmn. jregs HJ.
  destruct HF as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27 & _ & F72 & _).
  rewrite P1 in F1.
  unfold cell in F1, F8, F9, F18, F19, F20, F21, F22, F23, F24, F25, F26, F27, F72.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hmc as Hmc'.
  pose proof Htt2 as Htt2'. pose proof HSPH as HSPH'. unfold HIGHMEM_LO, ST_FRAME6a in HSPH'.
  pose proof (u64_range ra) as U1.
  pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  pose proof (u64_range (getr regs0 20)) as U20. pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25.
  pose proof (u64_range (getr regs0 26)) as U26. pose proof (u64_range (getr regs0 27)) as U27.
  run_open 40%nat [false]
      [RVal (EVar 37); RVal (EVar 48); RVal (EVar 49); RVal (EVar 50); RVal (EVar 51); RVal (EVar 52); RVal (EVar 53); RVal (EVar 54);
       RVal (EVar 55); RVal (EVar 56); RVal (EVar 57); RVal (EVar 58); RVal (EVar 59); RVal (EVar 60)]
      (KP ++ [(9, EAdd (EVar 38) (ELit 1)); (26, EVar 40); (7, EVar 41); (17, EVar 43); (6, EVar 44)])
      [S; 0; 0; 0; T; mc; n; 0; nl; k'; 0; mx'; mn'; SP; 0; 0;
       bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9);
       bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20);
       bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23);
       bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26);
       bv_unsigned (getr regs0 27)].
  6: (obF_acc; scm). 5: (L1SymSplitE1.l1sx_ob_sok; scm). 4: (L1SymSplitE1.l1sx_ob_fb; scm).
  3: (L1SymSplitE1.l1sx_ob_vb; scm). 2: (L1SymSplitE1.l1sx_ob_pins; scm). 1: (L1SymSplitE1.l1sx_ob_sc; scm).
  all: ub_close. all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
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
