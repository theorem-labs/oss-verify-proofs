(*           HELPER SPLIT (                              ,              's shape       ), proof only: lines 1-535 of the
   main text (source CompressBlk6a_4.fk.v, md5                                 ) byte for byte with #[local] Definition copies, then the main's dcode_siteA word
   for word (source lines 536-648) as <name>_h; the main proves each by its _h lemma with the same statement. *)
(* RETARGET     (                               ,                         ):    x1    x1 : the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                                    ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                   1 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(* b4 (seat of             ): compress_block on the both image, the distance's index, the distance code's send and the distance's extra bits, made by                           from the ASan text and the runs' files of                  What the both code changes (both-patched.dis l.134000-      ): the code points f + 0x740, f + 0x77c, f + 0x978, f + 0xb64; d1 x27, the index x10, the code x24, 4 * code x26, bi_valid x25, and the tables' addresses kept in x6 (with their complements in x10) across the cuts; the extra bits' send reads the frame cell SP + 32 (SPLA). The other comments are the ASan text's. *)
(* reloc14 640a78567b9df84a90770914fc2de3c7 *)
(* assembled by                *)
(* unit-d            (ASan trees.c): compress_block on the dsl ASan image, part 4: the distance code and its extra bits. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod BitsLib
  TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import CompressBlk6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmall6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrAlign6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CompressBlk6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.   (*                           's open-assert closers, qualified only *)
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*      step 1: carried word for word from the placed ASan twin (        ) by           *)
Unset Lia Cache. Unset Nia Cache.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the sites' stops: the loop head, END_BLOCK, the literal and match entries, after each bi_valid store, and the
   distance code's table index *)
#[local] Definition cbCA : cfg :=
  CFG FBc [] [EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xcc)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xeb4));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x338)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x174));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0xb64)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x51c));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x740)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x77c));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x978))] [].

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (LT DT : Z) (lfc ldl dfc ddl : arr) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation LB := (ds_lit_bufsize ds).
Local Abbreviation sn := (ds_sym_next ds).
Local Abbreviation SP := (sp - 144).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).

Hypothesis HH : CompressBlk6a_1.CBHa F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG.

Let HLb : BRH F S p PBL := CompressBlk6a_1.cba_L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HCF : call_frame F mem S PB PBL sp CB_FRAME6a := CompressBlk6a_1.cba_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HT := CompressBlk6a_1.cba_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT : 0 <= LT /\ LT + 1144 <= 2 ^ 63 := CompressBlk6a_1.cba_LT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT : 0 <= DT /\ DT + 120 <= 2 ^ 63 := CompressBlk6a_1.cba_DT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsn : 0 <= sn /\ sn + 3 < 2 ^ 31 := CompressBlk6a_1.cba_sn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLBr : 0 <= LB < 2 ^ 32 := CompressBlk6a_1.cba_LB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := CompressBlk6a_1.cba_PBL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := CompressBlk6a_1.cba_al _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPB0 : 0 < PB := CompressBlk6a_1.cba_pb0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT0 : 0 < LT /\ LT mod 2 = 0 := CompressBlk6a_1.cba_lt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT0 : 0 < DT /\ DT mod 2 = 0 := CompressBlk6a_1.cba_dt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlfc15 : forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 2 ^ 15 :=
  CompressBlk6a_1.cba_lfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdfc15 : forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 2 ^ 15 :=
  CompressBlk6a_1.cba_dfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSPH : HIGHMEM_LO + CB_FRAME6a <= sp := CompressBlk6a_1.cba_SPH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSP47 : sp <= 2 ^ 47 := CompressBlk6a_1.cba_SP47 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := CompressBlk6a_1.cba_AS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAP : amem_rng PB PBL := CompressBlk6a_1.cba_AP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HALT : amem_rng LT 1144 := CompressBlk6a_1.cba_ALT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HADT : amem_rng DT 120 := CompressBlk6a_1.cba_ADT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRI : rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) := CompressBlk6a_1.cba_RI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - CB_FRAME6a) CB_FRAME6a := CompressBlk6a_1.cba_RF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := CompressBlk6a_1.cba_RS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) := CompressBlk6a_1.cba_RSs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRP : rng RNG PB PBL := CompressBlk6a_1.cba_RP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRPs : rng RNG (shadow_of PB) (Z.of_nat (nshz PB PBL)) := CompressBlk6a_1.cba_RPs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRTAB : rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO) := CompressBlk6a_1.cba_RTAB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRLTs : rng RNG (shadow_of LT) (Z.of_nat (nshz LT 1144)) := CompressBlk6a_1.cba_RLTs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRDTs : rng RNG (shadow_of DT) (Z.of_nat (nshz DT 120)) := CompressBlk6a_1.cba_RDTs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRLT : rng RNG LT 1144 := CompressBlk6a_1.cba_RLT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRDT : rng RNG DT 120 := CompressBlk6a_1.cba_RDT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation PURE := (CompressBlk6a_1.PURE PBL ds).
Local Abbreviation GI := (CompressBlk6a_1.GI S p PBL).
Local Abbreviation GIF := (CompressBlk6a_1.GIF S p PBL sp).
Local Abbreviation CI := (CompressBlk6a_1.CI F mem0 S p PBL ds).
Local Abbreviation KREGSA := (CompressBlk6a_1.KREGSA S sp LT DT).
Local Abbreviation SHM := (CompressBlk6a_1.SHM S p PBL LT DT).
Local Abbreviation SPLA := (CompressBlk6a_1.SPLA S sp).
Local Abbreviation cbF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.cbF lfc ldl dfc ddl).
Local Abbreviation SHM_of := (CompressBlk6a_1.SHM_of F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation agree_GIF_GI := (CompressBlk6a_1.agree_GIF_GI F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation PURE_send := (CompressBlk6a_1.PURE_send F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).

(* the footprint: each object, and each object's shadow in the division form the checks compute *)
Lemma HRF' : rng RNG (sp - 144) 144.
Proof using HRF. exact HRF. Qed.
Lemma HRS' : rng RNG S 5968.
Proof using HRS. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HLb HRSs. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRSs]. Qed.
Lemma HRPd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HLb HPB0 HPBL HRPs. pose proof HLb as (_ & HPB & _). apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRPs]. Qed.
Lemma HRLTd : rng RNG (LT / 2 ^ 3 + 2147450880) ((LT + 1144 - 1) / 2 ^ 3 - LT / 2 ^ 3 + 1).
Proof using HLT HRLTs. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRLTs]. Qed.
Lemma HRDTd : rng RNG (DT / 2 ^ 3 + 2147450880) ((DT + 120 - 1) / 2 ^ 3 - DT / 2 ^ 3 + 1).
Proof using HDT HRDTs. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRDTs]. Qed.
Lemma HRTABd : rng RNG (addr! (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code)) 425.
Proof using HRTAB. exact HRTAB. Qed.
Lemma HAS5 : amem_rng S 5968.
Proof using HAS. exact HAS. Qed.
(* the static tables, _dist_code through base_dist's redzone *)
Lemma HATAB : amem_rng OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code 3392.
Proof using DT LT S. unfold amem_rng, SHB, HIGHMEM_LO. lia. Qed.
(* symex folds a table's shadow address (A + 4 i) / 8 into (A / 4 + i) / 2: back to the division by 8 *)
Lemma div2_as_div8 : forall X, X / 2 ^ 1 = (X * 4) / 2 ^ 3.
Proof using DT LT S. intros X. change (2 ^ 1) with 2. change (2 ^ 3) with (2 * 4). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.
Lemma div4_as_div8 : forall X, X / 2 ^ 2 = (X * 2) / 2 ^ 3.
Proof using DT LT S. intros X. change (2 ^ 2) with 4. change (2 ^ 3) with (4 * 2). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.

Local Ltac nf := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.cbF].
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
Local Ltac keep_arith :=   (*           (    , proof only): one pass over the Props, same result; see the note below *)
  let rec go :=
    match goal with
    | H : ?T |- _ =>
        lazymatch type of T with Prop => idtac end;
        tryif is_arithZ T then (revert H; go; intro H) else (clear H; go)
    | _ => idtac
    end in
  go.
(*            the earlier body, `repeat match goal with H : ?T |- _ => (Prop) tryif is_arithZ T then fail else clear H end`,
   re-scanned every kept arithmetic hypothesis before each clear (Ltac profile of CompressBlk6a_5:        is_arithZ calls,
   18 s of end_blkA). This one visits each Prop once: an arithmetic one is reverted and comes back (`intro H`) after the
   rest is done; any other Prop is cleared. *)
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
      | context [LT] => acc_div HRLTd
      | context [DT] => acc_div HRDTd
      | context [S] => acc_div HRSd
      | _ => nf; acc_div HRTABd
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
      | context [p_pending_buf p] => acc_by HRP
      | context [LT] => acc_by HRLT
      | context [DT] => acc_by HRDT
      | context [S] => acc_by HRS'
      | _ => nf; acc_by HRI
      end
  end.

Local Ltac umod1 := first [ rewrite zmod64_neg by lia; lia | rewrite Z.mod_small by lia; lia ].
Local Ltac umod := first [ umod1 | match goal with Hc : _ \/ _ = _ |- _ => destruct Hc; umod1 end
                         | match goal with Hc : _ < _ \/ _ |- _ => destruct Hc; umod1 end ].
Local Ltac zc :=
  change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *;
  repeat (rewrite (szwrap_small 32) by lia);
  rewrite ?srlw_not_zero by lia; rewrite ?srlw_not_zero_mod by lia;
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
        | apply (sh_apart_sub LT 1144 S 5968 _ _ _ HALT HAS5); lia
        | apply (sh_apart_sub LT 1144 (p_pending_buf p) PBL _ _ _ HALT HAP); lia
        | apply (sh_apart_sub DT 120 S 5968 _ _ _ HADT HAS5); lia
        | apply (sh_apart_sub DT 120 (p_pending_buf p) PBL _ _ _ HADT HAP); lia
        | apply (sh_apart_sub OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code 3392 S 5968 _ _ _ HATAB HAS5); lia
        | apply (sh_apart_sub OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code 3392 (p_pending_buf p) PBL _ _ _ HATAB HAP); lia ].

(* by the goal's shape: an access, a shadow read, a cell read, a pin, a shadow byte apart from a store, a bound *)
Local Ltac side_closer :=
  try solve [ lazymatch goal with
    | |- acc_in _ _ => symexF_acc
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 3 + 2147450880)) 1 = Some bs /\ _ => nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 1 + 2147450880)) 1 = Some bs /\ _ => rewrite div2_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 2 + 2147450880)) 1 = Some bs /\ _ => rewrite div4_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ _ _ = Some bs /\ _ => first [ nf; cb_read | nf; symex_read_auto ]
    | |- getr ?rs ?r = zw _ =>
        match goal with H : getr rs r = zw _ |- _ =>
          rewrite H; first [ reflexivity | f_equal; nf; lia
                           | lazymatch goal with |- zw ?a = zw ?b =>
                               lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                 apply bv_eq; vm_compute; reflexivity end end end ] end
    | |- _ / 2 ^ 3 + 2147450881 <= _ \/ _ => sepA
    | |- _ <= _ / 2 ^ 3 + 2147450880 \/ _ => sh_sep
    | |- context [_ / 2 ^ 3] => nf; first [ lia | div_lia0 ]
    | |- context [_ / 2 ^ 1] => nf; first [ lia | div_lia0 ]
    | |- context [_ / 2 ^ 2] => nf; first [ lia | div_lia0 ]
    | |- _ => first [ assumption
                    | nf; first [ assumption | lia
                                | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
                    | nf; symex_store_auto
                    | nf; symex_sok_auto
                    | nf; zc
                    | intros; nf; tab_range ]
    end ].

Local Ltac run fuel dirs rds pins pv A :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs cbCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (cbF A) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
Local Ltac run_open fuel dirs rds pins pv A :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs cbCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (cbF A) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symex_dbg s6a_segs cbCA fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6a_rom)
  end.

(* U's open_br, with the shadow facts (SHM) and every cell in rdn form (the read hook is sh_rd) *)
Local Ltac open_br HB HRC HP HAG HAG0 :=
  let P1 := fresh "Ppb" in let P2 := fresh "Pbinv" in let P3 := fresh "Pfc" in let P4 := fresh "Pdl" in
  let P5 := fresh "PLB" in let P6 := fresh "Psn" in let P7 := fresh "Plen" in
  pose proof HP as HP'; destruct HP' as (P1 & P2 & P3 & P4 & P5 & P6 & P7); unfold PBB in P1;
  let Hbv := fresh "Hbv" in let Hbb := fresh "Hbb" in let Hpd := fresh "Hpd" in
  pose proof P2 as HBI'; destruct HBI' as (Hbv & Hbb & Hpd);
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let Csn := fresh "Csn" in let Csb := fresh "Csb" in
  pose proof (dsl_sym_next _ _ _ _ _ _ _ _ Hsc) as Csn; pose proof (dsl_sym_buf _ _ _ _ _ _ _ _ Hsc) as Csb;
  dsred in Csn; dsred in Csb; try rewrite P6 in Csn; try rewrite P5 in Csb; clear Hsc;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5936; dsred in C5940; dsred in Cpb;
  unfold cell in Csn, Csb, C40, C16, C5936, C5940;
  let TL1 := fresh "TL1" in let TL2 := fresh "TL2" in let TD1 := fresh "TD1" in let TD2 := fresh "TD2" in
  destruct (HT _ _ HB P3 P4 HRC) as (TL1 & TL2 & TD1 & TD2);
  let HLT' := fresh "HLT'" in pose proof HLT as HLT';
  let HDT' := fresh "HDT'" in pose proof HDT as HDT';
  let Tlc := fresh "Tlc" in let Tdc := fresh "Tdc" in let Txl := fresh "Txl" in let Tbl := fresh "Tbl" in
  let Txd := fresh "Txd" in let Tbd := fresh "Tbd" in
  pose proof (length_code_cellsA _ _ trodA_ok6a HRC) as Tlc; pose proof (dist_code_cellsA _ _ trodA_ok6a HRC) as Tdc;
  pose proof (extra_lbits_cellsA _ _ trodA_ok6a HRC) as Txl; pose proof (base_length_cellsA _ _ trodA_ok6a HRC) as Tbl;
  pose proof (extra_dbits_cellsA _ _ trodA_ok6a HRC) as Txd; pose proof (base_dist_cellsA _ _ trodA_ok6a HRC) as Tbd;
  cbn [tr_length_code tr_dist_code tr_extra_lbits tr_base_length tr_extra_dbits tr_base_dist R6a] in Tlc, Tdc, Txl, Tbl, Txd, Tbd;
  let SH := fresh "SH" in pose proof (SHM_of _ (agree_GIF_GI _ _ HAG0 HAG)) as SH;
  let S1 := fresh "SH" in let S2 := fresh "SH" in let S3 := fresh "SH" in let S4 := fresh "SH" in
  let S5 := fresh "SH" in let S6 := fresh "SH" in let S7 := fresh "SH" in let S8 := fresh "SH" in
  let S9 := fresh "SH" in let S10 := fresh "SH" in let S11 := fresh "SH" in
  destruct SH as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11).

Local Ltac wr_tower MS MP :=
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in
              intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [ apply MS; lia | apply MP; lia ]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold CompressBlk6a_1.GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold CompressBlk6a_1.KREGSA, CompressBlk6a_1.EREGS; repeat split;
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
            first [reflexivity | f_equal; lia | f_equal; f_equal; lia | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia ].
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia ].
Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply srl_eq64'; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
(* the ASan forms: subw's shift amount is sign-extended (szwrap 32), so strip it before srl_eq64' (apply would otherwise
   unfold szwrap trying to match 0 - bv + 16) *)
Local Ltac st_flushA :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ nf; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; eapply nb_eqm2; [lia | rbm | nf; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; eapply nb_eqm2; [lia | rbm | nf; vcongr] ]
  | lia
  | nf; rewrite (szwrap_small 32 (0 - ds_bi_valid _ + 16)) by lia; apply srl_eq64'; [vrange | vwrap | lia]
  | nf; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia ].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

Local Ltac site_fin Hms HR Hfr HB HRC HP HAG MS MP tst tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clearA_wr _ _ HRC); wr_tower MS MP
                                 | split; [pure_fin HP | ag_tower HAG] ] ]
                 | tregs ]
      end
  end.

(* U's distance-code index (D6U/CompressBlk6u_3) *)
#[local] Definition dc_idx (d1 : Z) : Z := if d1 <? 256 then d1 else 256 + d1 / 2 ^ 7.

Lemma d_code_idx : forall d1, 0 <= d1 -> d_code d1 = arr_get dist_code_a (dc_idx d1).
Proof using .
  intros d1 Hd. clear -d1 Hd. unfold d_code, dc_idx. destruct (d1 <? 256); [reflexivity|].
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma dc_idx_range : forall d1, 0 <= d1 < 32768 -> 0 <= dc_idx d1 < 512.
Proof using .
  intros d1 Hd. clear -d1 Hd. unfold dc_idx. destruct (Z.ltb_spec d1 256); [lia|].
  split; [apply Z.add_nonneg_nonneg; [lia | apply Z.div_pos; lia]|].
  assert (d1 / 2 ^ 7 < 256) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.

(* ---- the distance's table index, from +0x4c8 to +0x4dc: s9 = d1 = dist - 1, t1 = dc_idx d1 ---- *)
Lemma dd_blkA : forall regs m sx d1,
  0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  KREGSA regs sx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (d1 + 1) ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x740)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x77c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ (KREGSA R sx /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw d1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dc_idx d1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code
        /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CompressBlk6a_1.CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HDT HLBr HLT HLb HPB0 HPBL HSP47 HSPH Hsn.
  intros regs m sx d1 Hsx Hd1 HK P26.
  destruct HK as ((P11 & P15 & P31 & P13 & P16 & P17 & P2) & P12 & P5 & P30 & P8 & P19 & P22 & P23 & P29).
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & _); unfold dsl_SIZE in HS'.
  pose proof HLT as HLT'. pose proof HDT as HDT'.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  unfold dc_idx. destruct (Z.ltb_spec d1 256) as [CD|CD].
  - run_open 40%nat [false; true] NoReads
        (CompressBlk6a_1.KPA ++ [(26, EAdd (EVar 40) (ELit 1))])
        [S; PB; 0; LB; 0; LT; DT; 0; d1; sx; sn; 0; SP; 0; 0; 0] (ds_pending_buf ds).
    6: (obF_acc; scm). 5: (L1SymSplitE1.l1sx_ob_sok; scm). 4: L1SymSplitE1.l1sx_cut_fb.
    14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm).
    11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm).
    8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm).
    5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_ob_vb; scm).
    2: (L1SymSplitE1.l1sx_ob_pins; scm). 1: (L1SymSplitE1.l1sx_ob_sc; scm).
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. regs_of HR Hfr.
  - assert (Hq : 2 <= d1 / 2 ^ 7 < 256) by (split; [apply Z.div_le_lower_bound; lia | apply Z.div_lt_upper_bound; lia]).
    run_open 40%nat [true; false; false] NoReads
        (CompressBlk6a_1.KPA ++ [(26, EAdd (EVar 40) (ELit 1))])
        [S; PB; 0; LB; 0; LT; DT; 0; d1; sx; sn; 0; SP; 0; 0; 0] (ds_pending_buf ds).
    6: (obF_acc; scm). 5: (L1SymSplitE1.l1sx_ob_sok; scm). 4: L1SymSplitE1.l1sx_cut_fb.
    14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm).
    11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm).
    8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm).
    5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_ob_vb; scm).
    2: (L1SymSplitE1.l1sx_ob_pins; scm). 1: (L1SymSplitE1.l1sx_ob_sc; scm).
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* ---- the distance code: send_bits (dfc[dc], ddl[dc]) with dc = _dist_code[idx], from +0x4dc to after the bi_valid
   store (+0x60c), with s10 = dc, s8 = 4 dc and s11 = the new bi_valid ---- *)
(*                case cut (                   ): case 1 of dcode_siteA_h (its `destruct (Z.ltb_spec (16 - arr_get ddl (arr_get dist_code_a ` sentence) as a Section lemma: the
   same statement with the case premise added; the parent's prefix and this case word for word; proof only. *)
(** dcode_siteA_h_flush_fin: a Qed cut of the lemma below (its tail at this point; the statement is the proof context there) *)
Lemma dcode_siteA_h_flush_fin :
  forall (regs : bvmap 5 (bv 64))
    (m0 : forall _ : bv 64, option (bv 8))
    (m : forall _ : bv 64, option (bv 8))
    (s : deflate_state)
    (sx : Z)
    (idx : Z)
    (d1 : Z)
    (HB : BR s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc F mem0 S p PBL m s)
    (HRC : trees_rod_clearA m)
    (HP : CompressBlk6a_1.PURE PBL ds s)
    (HAG : agree_out (CompressBlk6a_1.GI S p PBL) m0 m)
    (HAG0 : agree_out (CompressBlk6a_1.GIF S p PBL sp) mem m0)
    (Hidx : and (Z.le 0 idx) (Z.lt idx 512))
    (Hsx : and (Z.le 0 sx) (Z.lt (Z.add sx 3) (Z.pow 2 31)))
    (Hd1 : and (Z.le 0 d1) (Z.lt d1 32768))
    (Hroom : Z.le (Z.add (ds_pending s) 2) PBL)
    (Vdl : and (Z.le 0 (@arr_get Z ddl (@arr_get Z dist_code_a idx))) (Z.le (@arr_get Z ddl (@arr_get Z dist_code_a idx)) 15))
    (P11 : @eq (bv 64) (getr regs 11) (zw LT))
    (P15 : @eq (bv 64) (getr regs 15) (zw (Z.add S 5940)))
    (P31 : @eq (bv 64) (getr regs 31) (zw (Z.add S 5936)))
    (P13 : @eq (bv 64) (getr regs 13) (zw (Z.add S 16)))
    (P16 : @eq (bv 64) (getr regs 16) (zw (Z.add S 40)))
    (P17 : @eq (bv 64) (getr regs 17) (zw 2147450880))
    (P2 : @eq (bv 64) (getr regs 2) (zw (Z.sub sp 144)))
    (P12 : @eq (bv 64) (getr regs 12) (zw DT))
    (P5 : @eq (bv 64) (getr regs 5) (zw (Z.add S 5888)))
    (P30 : @eq (bv 64) (getr regs 30) (zw sx))
    (P8 : @eq (bv 64) (getr regs 8) (zw 16))
    (P19 : @eq (bv 64) (getr regs 19) (zw (Z.add S 5900)))
    (P22 : @eq (bv 64) (getr regs 22) (zw (Z.add (Z.div (Z.add S 5888) (Z.pow 2 3)) 2147450880)))
    (P23 : @eq (bv 64) (getr regs 23) (zw (Z.add (Z.div (Z.add S 5940) (Z.pow 2 3)) 2147450880)))
    (P29 : @eq (bv 64) (getr regs 29) (zw (Z.add (Z.div (Z.add S 5900) (Z.pow 2 3)) 2147450880)))
    (P27 : @eq (bv 64) (getr regs 27) (zw d1))
    (P10 : @eq (bv 64) (getr regs 10) (zw idx))
    (P6 : @eq (bv 64) (getr regs 6) (zw AddrAU.d__dist_code))
    (Ppb : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (@arr_len Z (ds_pending_buf s)))), and (Z.le 0 (@arr_get Z (ds_pending_buf s) i)) (Z.lt (@arr_get Z (ds_pending_buf s) i) 256))
    (Pbinv : BINV PBL s)
    (Pfc : forall t : tree_id, @eq arr (tree_fc s t) (tree_fc ds t))
    (Pdl : forall t : tree_id, @eq arr (tree_dl s t) (tree_dl ds t))
    (PLB : @eq Z (ds_lit_bufsize s) (ds_lit_bufsize ds))
    (Psn : @eq Z (ds_sym_next s) (ds_sym_next ds))
    (Plen : @eq Z (@arr_len Z (ds_pending_buf s)) PBL)
    (Hbv : and (Z.le 0 (ds_bi_valid s)) (Z.le (ds_bi_valid s) 16))
    (Hbb : and (Z.le 0 (ds_bi_buf s)) (Z.lt (ds_bi_buf s) (Z.pow 2 16)))
    (Hpd : and (Z.le 0 (ds_pending s)) (Z.le (ds_pending s) PBL))
    (HS' : and (Z.le 0 S) (Z.le (Z.add S 5968) (Z.pow 2 63)))
    (HPB' : and (Z.le 0 (p_pending_buf p)) (Z.le (Z.add (p_pending_buf p) PBL) (Z.pow 2 63)))
    (HD : or (Z.le (Z.add S 5968) (p_pending_buf p)) (Z.le (Z.add (p_pending_buf p) PBL) S))
    (MS : forall (x : bv 64) (_ : and (Z.le S (@bv_unsigned 64 x)) (Z.lt (@bv_unsigned 64 x) (Z.add S 5968))), not (@eq (option (bv 8)) (m x) (@None (bv 8))))
    (MP : forall (x : bv 64) (_ : and (Z.le (p_pending_buf p) (@bv_unsigned 64 x)) (Z.lt (@bv_unsigned 64 x) (Z.add (p_pending_buf p) PBL))), not (@eq (option (bv 8)) (m x) (@None (bv 8))))
    (Csn : @eq (option (list (bv 8))) (rdn s6a_segs m (zw (Z.add S 5900)) 4) (@Some (list (bv 8)) (Z_to_le_bytes 4 (ds_sym_next ds))))
    (Csb : @eq (option (list (bv 8))) (rdn s6a_segs m (zw (Z.add S 5888)) 8) (@Some (list (bv 8)) (Z_to_le_bytes 8 (Z.add (p_pending_buf p) (ds_lit_bufsize ds)))))
    (C40 : @eq (option (list (bv 8))) (rdn s6a_segs m (zw (Z.add S 40)) 8) (@Some (list (bv 8)) (Z_to_le_bytes 8 (ds_pending s))))
    (C16 : @eq (option (list (bv 8))) (rdn s6a_segs m (zw (Z.add S 16)) 8) (@Some (list (bv 8)) (Z_to_le_bytes 8 (p_pending_buf p))))
    (C5936 : @eq (option (list (bv 8))) (rdn s6a_segs m (zw (Z.add S 5936)) 2) (@Some (list (bv 8)) (Z_to_le_bytes 2 (ds_bi_buf s))))
    (C5940 : @eq (option (list (bv 8))) (rdn s6a_segs m (zw (Z.add S 5940)) 4) (@Some (list (bv 8)) (Z_to_le_bytes 4 (ds_bi_valid s))))
    (Cpb : cells s6a_segs m (p_pending_buf p) 1 1 PBL (@arr_get Z (ds_pending_buf s)))
    (TL1 : cells s6a_segs m LT 4 2 286 (@arr_get Z lfc))
    (TL2 : cells s6a_segs m (Z.add LT 2) 4 2 286 (@arr_get Z ldl))
    (TD1 : cells s6a_segs m DT 4 2 30 (@arr_get Z dfc))
    (TD2 : cells s6a_segs m (Z.add DT 2) 4 2 30 (@arr_get Z ddl))
    (HLT' : and (Z.le 0 LT) (Z.le (Z.add LT 1144) (Z.pow 2 63)))
    (HDT' : and (Z.le 0 DT) (Z.le (Z.add DT 120) (Z.pow 2 63)))
    (Tlc : cells s6a_segs m AddrAU.d__length_code 1 1 256 (@arr_get Z length_code_a))
    (Tdc : cells s6a_segs m AddrAU.d__dist_code 1 1 512 (@arr_get Z dist_code_a))
    (Txl : cells s6a_segs m AddrAU.d_extra_lbits 4 4 29 (@arr_get Z extra_lbits_a))
    (Tbl : cells s6a_segs m AddrAU.d_base_length 4 4 29 (@arr_get Z base_length_a))
    (Txd : cells s6a_segs m AddrAU.d_extra_dbits 4 4 30 (@arr_get Z extra_dbits_a))
    (Tbd : cells s6a_segs m AddrAU.d_base_dist 4 4 30 (@arr_get Z base_dist_a))
    (SH0 : shz0 s6a_segs m S 5968)
    (SH1 : shz0 s6a_segs m (p_pending_buf p) PBL)
    (SH2 : shz0 s6a_segs m LT 1144)
    (SH3 : shz0 s6a_segs m DT 120)
    (SH4 : shz0 s6a_segs m AddrAU.d__length_code 256)
    (SH5 : shz0 s6a_segs m AddrAU.d__dist_code 512)
    (SH6 : shz0 s6a_segs m AddrAU.d_extra_lbits 112)
    (SH7 : shz0 s6a_segs m AddrAU.d_base_length 112)
    (SH8 : shz0 s6a_segs m AddrAU.d_extra_dbits 120)
    (SH9 : shz0 s6a_segs m AddrAU.d_base_dist 120)
    (SH10 : shz s6a_segs m AddrAU.d_extra_lbits 116)
    (Hdc : and (Z.le 0 (@arr_get Z dist_code_a idx)) (Z.lt (@arr_get Z dist_code_a idx) 30))
    (Edl : @eq Z (pb ddl (@arr_get Z dist_code_a idx)) (@arr_get Z ddl (@arr_get Z dist_code_a idx)))
    (Vfc : and (Z.le 0 (@arr_get Z dfc (@arr_get Z dist_code_a idx))) (Z.lt (@arr_get Z dfc (@arr_get Z dist_code_a idx)) (Z.pow 2 15)))
    (Efc : @eq Z (pb dfc (@arr_get Z dist_code_a idx)) (@arr_get Z dfc (@arr_get Z dist_code_a idx)))
    (HDTa : Z.lt 0 DT)
    (HDTb : @eq Z (Z.modulo DT 2) 0)
    (HPB0' : Z.lt 0 (p_pending_buf p))
    (BS : and (Z.le 0 S) (Z.le (Z.add S 5968) (Z.pow 2 47)))
    (BP : and (Z.le 0 (p_pending_buf p)) (Z.le (Z.add (p_pending_buf p) PBL) (Z.pow 2 47)))
    (BD : and (Z.le 0 DT) (Z.le (Z.add DT 120) (Z.pow 2 47)))
    (HSPH' : Z.le (Z.add 17594333495296 144) sp)
    (CF0 : Z.lt (Z.sub 16 (@arr_get Z ddl (@arr_get Z dist_code_a idx))) (ds_bi_valid s))
    (CF : Z.lt (Z.sub 16 (@arr_get Z ddl (@arr_get Z dist_code_a idx))) (ds_bi_valid s))
    (R : bvmap 5 (bv 64))
    (HR : regs_ok (mkE regs (@app Z (@cons Z S (@cons Z (p_pending_buf p) (@cons Z (ds_pending s) (@cons Z (ds_lit_bufsize ds) (@cons Z (ds_bi_valid s) (@cons Z LT (@cons Z DT (@cons Z 0 (@cons Z d1 (@cons Z sx (@cons Z (ds_sym_next ds) (@cons Z 0 (@cons Z (Z.sub sp 144) (@cons Z 0 (@cons Z idx (@cons Z (ds_bi_buf s) (@nil Z))))))))))))))))) NoVals) (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s)) F0') (@cons expr (EVar 0) (@cons expr (EVar 1) (@cons expr (EVar 44) (@cons expr (EVar 3) (@cons expr (EVar 4) (@cons expr (EAdd (EVar 32) (ELit 5888)) (@cons expr (ELit AddrAU.d_extra_dbits) (@cons expr (EApp1 4 (EApp1 6 (EVar 46))) (@cons expr (ELit 16) (@cons expr (ELit 31) (@cons expr (ELit (-(addr! (AddrAU.d_extra_dbits + 0x1)))) (@cons expr (EVar 37) (@cons expr (EVar 38) (@cons expr (EAdd (EVar 32) (ELit 16)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5936)) 3) (ELit 2147450880)) (@cons expr (EAdd (EVar 32) (ELit 5940)) (@cons expr (EAdd (EVar 32) (ELit 40)) (@cons expr (ELit 2147450880) (@cons expr (EVar 33) (@cons expr (EAdd (EVar 32) (ELit 5900)) (@cons expr (EOr (ESx 16 (EVar 47)) (EOpqw ALU_SLL (EApp1 3 (EApp1 6 (EVar 46))) (EVar 36))) (@cons expr (ELtb (EAdd (EVar 33) (EVar 34)) (ELit 1)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5888)) 3) (ELit 2147450880)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5940)) 3) (ELit 2147450880)) (@cons expr (EApp1 6 (EVar 46)) (@cons expr (EAdd (EAdd (EApp1 4 (EApp1 6 (EVar 46))) (EVar 36)) (ELit (-16))) (@cons expr (EShl (EApp1 6 (EVar 46)) 2) (@cons expr (EVar 40) (@cons expr (EAdd (ESub (ELit 0) (EVar 36)) (ELit 16)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5900)) 3) (ELit 2147450880)) (@cons expr (EVar 41) (@cons expr (EAdd (EVar 32) (ELit 5936)) (@nil expr))))))))))))))))))))))))))))))))) R)
    (Hfr : forall (r : bv 5) (_ : @eq bool (reg_in r (@cons (bv 5) 6%bv (@cons (bv 5) 7%bv (@cons (bv 5) 9%bv (@cons (bv 5) 10%bv (@cons (bv 5) 14%bv (@cons (bv 5) 18%bv (@cons (bv 5) 20%bv (@cons (bv 5) 21%bv (@cons (bv 5) 24%bv (@cons (bv 5) 25%bv (@cons (bv 5) 26%bv (@cons (bv 5) 28%bv (@nil (bv 5))))))))))))))) false), @eq (bv 64) (getr R r) (getr regs r))
    (Hinv : inv_ok s6a_segs m (mkE regs (@app Z (@cons Z S (@cons Z (p_pending_buf p) (@cons Z (ds_pending s) (@cons Z (ds_lit_bufsize ds) (@cons Z (ds_bi_valid s) (@cons Z LT (@cons Z DT (@cons Z 0 (@cons Z d1 (@cons Z sx (@cons Z (ds_sym_next ds) (@cons Z 0 (@cons Z (Z.sub sp 144) (@cons Z 0 (@cons Z idx (@cons Z (ds_bi_buf s) (@nil Z))))))))))))))))) NoVals) (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s)) F0') {| s_pc := ELit (addr! (AddrAU.f_compress_block + 0x978)); s_regs := @cons expr (EVar 0) (@cons expr (EVar 1) (@cons expr (EVar 44) (@cons expr (EVar 3) (@cons expr (EVar 4) (@cons expr (EAdd (EVar 32) (ELit 5888)) (@cons expr (ELit AddrAU.d_extra_dbits) (@cons expr (EApp1 4 (EApp1 6 (EVar 46))) (@cons expr (ELit 16) (@cons expr (ELit 31) (@cons expr (ELit (-(addr! (AddrAU.d_extra_dbits + 0x1)))) (@cons expr (EVar 37) (@cons expr (EVar 38) (@cons expr (EAdd (EVar 32) (ELit 16)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5936)) 3) (ELit 2147450880)) (@cons expr (EAdd (EVar 32) (ELit 5940)) (@cons expr (EAdd (EVar 32) (ELit 40)) (@cons expr (ELit 2147450880) (@cons expr (EVar 33) (@cons expr (EAdd (EVar 32) (ELit 5900)) (@cons expr (EOr (ESx 16 (EVar 47)) (EOpqw ALU_SLL (EApp1 3 (EApp1 6 (EVar 46))) (EVar 36))) (@cons expr (ELtb (EAdd (EVar 33) (EVar 34)) (ELit 1)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5888)) 3) (ELit 2147450880)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5940)) 3) (ELit 2147450880)) (@cons expr (EApp1 6 (EVar 46)) (@cons expr (EAdd (EAdd (EApp1 4 (EApp1 6 (EVar 46))) (EVar 36)) (ELit (-16))) (@cons expr (EShl (EApp1 6 (EVar 46)) 2) (@cons expr (EVar 40) (@cons expr (EAdd (ESub (ELit 0) (EVar 36)) (ELit 16)) (@cons expr (EAdd (EShr (EAdd (EVar 32) (ELit 5900)) 3) (ELit 2147450880)) (@cons expr (EVar 41) (@cons expr (EAdd (EVar 32) (ELit 5936)) (@nil expr)))))))))))))))))))))))))))))))); s_log := @cons sentry {| e_s := EVar 32; e_k := 5940; e_w := 4; e_v := EAdd (EAdd (EApp1 4 (EApp1 6 (EVar 46))) (EVar 36)) (ELit (-16)) |} (@cons sentry {| e_s := EVar 32; e_k := 5936; e_w := 2; e_v := EOpqw ALU_SRL (EApp1 3 (EApp1 6 (EVar 46))) (EAdd (ESub (ELit 0) (EVar 36)) (ELit 16)) |} (@cons sentry {| e_s := EAdd (EVar 33) (EVar 34); e_k := 1; e_w := 1; e_v := EZx 8 (EShr (EOr (ESx 16 (EVar 47)) (EOpqw ALU_SLL (EApp1 3 (EApp1 6 (EVar 46))) (EVar 36))) 8) |} (@cons sentry {| e_s := EVar 32; e_k := 40; e_w := 8; e_v := EAdd (EVar 34) (ELit 2) |} (@cons sentry {| e_s := EAdd (EVar 33) (EVar 34); e_k := 0; e_w := 1; e_v := EOr (ESx 16 (EVar 47)) (EOpqw ALU_SLL (EApp1 3 (EApp1 6 (EVar 46))) (EVar 36)) |} (@cons sentry {| e_s := EVar 32; e_k := 40; e_w := 8; e_v := EAdd (EVar 34) (ELit 1) |} (@cons sentry {| e_s := EVar 32; e_k := 5936; e_w := 2; e_v := EOr (ESx 16 (EVar 47)) (EOpqw ALU_SLL (EApp1 3 (EApp1 6 (EVar 46))) (EVar 36)) |} (@nil sentry))))))); s_next := 48; s_vb := @cons (prod nat Z) (@pair nat Z 32%nat 9223372036854775808) (@cons (prod nat Z) (@pair nat Z 33%nat 9223372036854775808) (@cons (prod nat Z) (@pair nat Z 34%nat 9223372036854775808) (@cons (prod nat Z) (@pair nat Z 35%nat 4294967296) (@cons (prod nat Z) (@pair nat Z 36%nat 17) (@cons (prod nat Z) (@pair nat Z 37%nat 9223372036854775808) (@cons (prod nat Z) (@pair nat Z 38%nat 9223372036854775808) (@cons (prod nat Z) (@pair nat Z 39%nat 256) (@cons (prod nat Z) (@pair nat Z 40%nat 32768) (@cons (prod nat Z) (@pair nat Z 41%nat ((AddrAU.f__ZNK6__asan23StackAddressDescription5PrintEv + 0x380) / 2 ^ 3 + 2147450880)) (@cons (prod nat Z) (@pair nat Z 42%nat ((AddrAU.f__ZNK6__asan23StackAddressDescription5PrintEv + 0x398) / 2 ^ 3 + 2147450880)) (@cons (prod nat Z) (@pair nat Z 43%nat 30) (@cons (prod nat Z) (@pair nat Z 44%nat 9223372036854775808) (@cons (prod nat Z) (@pair nat Z 45%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 46%nat 512) (@cons (prod nat Z) (@pair nat Z 47%nat 65536) (@cons (prod nat Z) (@pair nat Z 48%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 49%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 50%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 51%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 52%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 53%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 54%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 55%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 56%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 57%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 58%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 0%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 1%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 2%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 3%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 4%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 5%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 6%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 7%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 8%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 9%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 10%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 11%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 12%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 13%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 14%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 15%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 16%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 17%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 18%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 19%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 20%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 21%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 22%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 23%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 24%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 25%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 26%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 27%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 28%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 29%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 30%nat 18446744073709551616) (@cons (prod nat Z) (@pair nat Z 31%nat 18446744073709551616) (@nil (prod nat Z)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))); s_flat := @cons region {| r_s := EShr (EAdd (EVar 46) (ELit AddrAU.d__dist_code)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EVar 46; r_lo := AddrAU.d__dist_code; r_hi := (addr! (AddrAU.d__dist_code + 0x1)) |} (@cons region {| r_s := EShr (EAdd (EAdd (EVar 38) (EShl (EApp1 6 (EVar 46)) 2)) (ELit 2)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EShr (EAdd (EVar 32) (ELit 5940)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EAdd (EVar 38) (EShl (EApp1 6 (EVar 46)) 2); r_lo := 0; r_hi := 4 |} (@cons region {| r_s := EShr (EAdd (EVar 38) (EShl (EApp1 6 (EVar 46)) 2)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |} (@cons region {| r_s := EShr (EAdd (EVar 32) (ELit 5936)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EShr (EAdd (EVar 32) (ELit 16)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EShr (EAdd (EVar 32) (ELit 40)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EShr (EAdd (EVar 33) (EVar 34)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 2 |} (@cons region {| r_s := EShr (EAdd (EAdd (EVar 33) (EVar 34)) (ELit 1)) 3; r_lo := 2147450880; r_hi := 2147450881 |} (@cons region {| r_s := EVar 32; r_lo := 5936; r_hi := 5938 |} (@cons region {| r_s := EVar 32; r_lo := 40; r_hi := 48 |} (@cons region {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 1 |} (@cons region {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 1; r_hi := 2 |} (@cons region {| r_s := EVar 32; r_lo := 5940; r_hi := 5944 |} (@nil region)))))))))))))))))); s_dj := @cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 5940)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 5940)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 2 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EAdd (EVar 33) (EVar 34)) (ELit 1)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 2 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EAdd (EVar 33) (EVar 34)) (ELit 1)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |}) (@cons (prod region region) (@pair region region {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |} {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 2 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 40)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 2 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 16)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 2 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 5936)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 5936)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 2 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 33) (EVar 34)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 40)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |}) (@cons (prod region region) (@pair region region {| r_s := EShr (EAdd (EVar 32) (ELit 16)) 3; r_lo := 2147450880; r_hi := 2147450881 |} {| r_s := EVar 32; r_lo := 16; r_hi := 5944 |}) (@nil (prod region region))))))))))))); s_sok := @cons region {| r_s := EVar 32; r_lo := 5936; r_hi := 5938 |} (@cons region {| r_s := EVar 32; r_lo := 40; r_hi := 48 |} (@cons region {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 0; r_hi := 1 |} (@cons region {| r_s := EAdd (EVar 33) (EVar 34); r_lo := 1; r_hi := 2 |} (@cons region {| r_s := EVar 32; r_lo := 5940; r_hi := 5944 |} (@nil region))))); s_rd := @cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EAdd (EVar 33) (EVar 34)) (ELit 1)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EVar 33) (EVar 34)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar 32) 16) 8%nat) (EVar 33)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar 32) 40) 8%nat) (EVar 34)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EVar 32) (ELit 40)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EVar 32) (ELit 16)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar 32) 5936) 2%nat) (EVar 47)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EVar 32) (ELit 5936)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EAdd (EVar 38) (EShl (EApp1 6 (EVar 46)) 2)) 0) 2%nat) (EApp1 3 (EApp1 6 (EVar 46)))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar 32) 5940) 4%nat) (EVar 36)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EVar 38) (EShl (EApp1 6 (EVar 46)) 2)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EAdd (EVar 38) (EShl (EApp1 6 (EVar 46)) 2)) 2) 2%nat) (EApp1 4 (EApp1 6 (EVar 46)))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EVar 32) (ELit 5940)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EAdd (EVar 38) (EShl (EApp1 6 (EVar 46)) 2)) (ELit 2)) 3) 2147450880) 1%nat) (ELit 0)) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EVar 46) AddrAU.d__dist_code) 1%nat) (EApp1 6 (EVar 46))) (@cons (prod (prod (prod expr Z) nat) expr) (@pair (prod (prod expr Z) nat) expr (@pair (prod expr Z) nat (@pair expr Z (EShr (EAdd (EVar 46) (ELit AddrAU.d__dist_code)) 3) 2147450880) 1%nat) (ELit 0)) (@nil (prod (prod (prod expr Z) nat) expr))))))))))))))))) |})
    (Hms : mstepsF s6a_segs RNG (@mkst fx regs (waddr! (AddrAU.f_compress_block + 0x77c)) m s6a_rom) (@mkst fx R (waddr! (AddrAU.f_compress_block + 0x978)) (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes m (zw (Z.add S 5936)) (Z_to_le_bytes 2 (Z.lor (szwrap 16 (ds_bi_buf s)) (zaluw ALU_SLL (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 3 (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 6 idx)) (ds_bi_valid s))))) (zw (Z.add S 40)) (Z_to_le_bytes 8 (Z.add (ds_pending s) 1))) (zw (Z.add (p_pending_buf p) (ds_pending s))) (Z_to_le_bytes 1 (Z.lor (szwrap 16 (ds_bi_buf s)) (zaluw ALU_SLL (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 3 (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 6 idx)) (ds_bi_valid s))))) (zw (Z.add S 40)) (Z_to_le_bytes 8 (Z.add (ds_pending s) 2))) (zw (Z.add (Z.add (p_pending_buf p) (ds_pending s)) 1)) (Z_to_le_bytes 1 (Z.modulo (Z.div (Z.lor (szwrap 16 (ds_bi_buf s)) (zaluw ALU_SLL (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 3 (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 6 idx)) (ds_bi_valid s))) (Z.pow 2 8)) (Z.pow 2 8)))) (zw (Z.add S 5936)) (Z_to_le_bytes 2 (zaluw ALU_SRL (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 3 (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 6 idx)) (Z.add (Z.sub 0 (ds_bi_valid s)) 16)))) (zw (Z.add S 5940)) (Z_to_le_bytes 4 (Z.add (Z.add (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 4 (CompressBlk6u_1.cbF lfc ldl dfc ddl (ds_pending_buf s) 6 idx)) (ds_bi_valid s)) (-16)))) s6a_rom)),
  @ex (bvmap 5 (bv 64)) (fun R0 : bvmap 5 (bv 64) => @ex (forall _ : bv 64, option (bv 8)) (fun m' : forall _ : bv 64, option (bv 8) => and (mstepsF s6a_segs RNG (@mkst fx regs (waddr! (AddrAU.f_compress_block + 0x77c)) m s6a_rom) (@mkst fx R0 (waddr! (AddrAU.f_compress_block + 0x978)) m' s6a_rom)) (and (CompressBlk6a_1.CI F mem0 S p PBL ds m0 m' (send_bits s (@arr_get Z dfc (@arr_get Z dist_code_a idx)) (@arr_get Z ddl (@arr_get Z dist_code_a idx)))) (and (CompressBlk6a_1.KREGSA S sp LT DT R0 sx) (and (@eq (bv 64) (getr R0 27) (zw d1)) (and (@eq (bv 64) (getr R0 24) (zw (@arr_get Z dist_code_a idx))) (and (@eq (bv 64) (getr R0 26) (zw (Z.mul (@arr_get Z dist_code_a idx) 4))) (and (@eq (bv 64) (getr R0 25) (zw (ds_bi_valid (send_bits s (@arr_get Z dfc (@arr_get Z dist_code_a idx)) (@arr_get Z ddl (@arr_get Z dist_code_a idx)))))) (and (@eq (bv 64) (getr R0 6) (zw AddrAU.d_extra_dbits)) (and (@eq (bv 64) (getr R0 10) (zw (Z.lxor AddrAU.d_extra_dbits (-1)))) (forall (r : bv 5) (_ : @eq bool (reg_in r CompressBlk6a_1.CLOBI) false), @eq (bv 64) (getr R0 r) (getr regs r)))))))))))).
Proof using HADT HAP HAS HDT HDT0 HLBr HLT HLb HPB0 HPBL HRDT HRDTs HRI HRP HRPs HRS HRSs HRTAB HSP47 HSPH HT Hdfc15 Hsn.
  intros regs m0 m s sx idx d1 HB HRC HP HAG HAG0 Hidx Hsx Hd1 Hroom Vdl P11 P15 P31 P13 P16 P17 P2 P12 P5 P30 P8 P19 P22 P23 P29 P27 P10 P6 Ppb Pbinv Pfc Pdl PLB Psn Plen Hbv Hbb Hpd HS' HPB' HD MS MP Csn Csb C40 C16 C5936 C5940 Cpb TL1 TL2 TD1 TD2 HLT' HDT' Tlc Tdc Txl Tbl Txd Tbd SH0 SH1 SH2 SH3 SH4 SH5 SH6 SH7 SH8 SH9 SH10 Hdc Edl Vfc Efc HDTa HDTb HPB0' BS BP BD HSPH' CF0 CF R HR Hfr Hinv Hms.
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_flush nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
            split; [bv_flush (25%bv : reg) HR nf|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; fr_weak Hfr).
Qed.

Lemma dcode_siteA_h_flush : forall regs m0 m s sx idx d1,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> 0 <= idx < 512 -> 0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  let dc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.dist_code_a idx in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc <= 15 ->
  KREGSA regs sx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw d1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code ->
  let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get dfc dc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc) in
  16 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x77c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x978)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' s2
    /\ (KREGSA R sx /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw d1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dc * 4)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s2)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_dbits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_dbits (-1))
        /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CompressBlk6a_1.CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HADT HAP HAS HDT HDT0 HLBr HLT HLb HPB0 HPBL HRDT HRDTs HRI HRP HRPs HRS HRSs HRTAB HSP47 HSPH HT Hdfc15 Hsn.
  intros regs m0 m s sx idx d1 (HB & HRC & HP & HAG) HAG0 Hidx Hsx Hd1. cbv zeta. intros Hroom Vdl HK P27 P10 P6.
  open_br HB HRC HP HAG HAG0.
  destruct HK as ((P11 & P15 & P31 & P13 & P16 & P17 & P2) & P12 & P5 & P30 & P8 & P19 & P22 & P23 & P29).
  pose proof (dist_code_bound idx) as Hdc.
  assert (Edl : pb ddl (arr_get dist_code_a idx) = arr_get ddl (arr_get dist_code_a idx)) by (apply pb_small; lia).
  pose proof (Hdfc15 (arr_get dist_code_a idx) ltac:(lia)) as Vfc.
  assert (Efc : pb dfc (arr_get dist_code_a idx) = arr_get dfc (arr_get dist_code_a idx)) by (apply pb_small; lia).
  pose proof HDT0 as (HDTa & HDTb). pose proof HPB0 as HPB0'.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HAS5) as BS. pose proof (CompressBlk6a_1.amem_bnd _ _ HAP) as BP.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HADT) as BD.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  unfold sb_room, Buf_size in Hroom.
  intros CF0.
  destruct (Z.ltb_spec (16 - arr_get ddl (arr_get dist_code_a idx)) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - run_open 160%nat [false; false; false; false; false; false; false; false; false; false; false; false; false;
        false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true;
        false]
            [RVal (ELit 0); RVal (EApp1 6 (EVar 46)); RVal (ELit 0); RVal (ELit 0);
             RVal (EApp1 4 (EApp1 6 (EVar 46))); RVal (ELit 0); RVal (EVar 36); RVal (EApp1 3 (EApp1 6 (EVar 46)));
             RVal (ELit 0); RVal (EVar 47); RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (EVar 33);
             RVal (ELit 0); RVal (ELit 0)]
        (CompressBlk6a_1.KPA ++ [(27, EVar 40); (10, EVar 46); (6, ELit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; 0; SP; 0; idx; ds_bi_buf s] (ds_pending_buf s).
    6: obF_acc_pre. 38: (try symexF_acc; scm). 37: (try symexF_acc; scm). 36: (try symexF_acc; scm).
    35: (try symexF_acc; scm). 34: (try symexF_acc; scm). 33: (try symexF_acc; scm). 32: (try symexF_acc; scm).
    31: (try symexF_acc; scm). 30: (try symexF_acc; scm). 29: (try symexF_acc; scm). 28: (try symexF_acc; scm).
    27: (try symexF_acc; scm). 26: (try symexF_acc; scm). 25: (try symexF_acc; scm). 24: (try symexF_acc; scm).
    23: (try symexF_acc; scm). 22: (try symexF_acc; scm). 21: (try symexF_acc; scm). 20: (try symexF_acc; scm).
    19: (try symexF_acc; scm). 18: (try symexF_acc; scm). 17: (try symexF_acc; scm). 16: (try symexF_acc; scm).
    15: (try symexF_acc; scm). 14: (try symexF_acc; scm). 13: (try symexF_acc; scm). 12: (try symexF_acc; scm).
    11: (try symexF_acc; scm). 10: (try symexF_acc; scm). 9: (try symexF_acc; scm). 8: (try symexF_acc; scm).
    7: (try symexF_acc; scm). 6: (try symexF_acc; scm). 5: L1SymSplitE1.l1sx_cut_sok.
    22: (L1SymSplitE1.l1sx_go; scm). 21: (L1SymSplitE1.l1sx_go; scm). 20: (L1SymSplitE1.l1sx_go; scm).
    19: (L1SymSplitE1.l1sx_go; scm). 18: (L1SymSplitE1.l1sx_go; scm). 17: (L1SymSplitE1.l1sx_go; scm).
    16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm). 14: (L1SymSplitE1.l1sx_go; scm).
    13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm).
    10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm).
    7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm).
    4: L1SymSplitE1.l1sx_cut_fb. 14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm).
    12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm).
    9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm).
    6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_go; scm).
    3: (L1SymSplitE1.l1sx_ob_vb; scm). 2: (L1SymSplitE1.l1sx_ob_pins; scm). 1: L1SymSplitE1.l1sx_cut_sc.
    58: (L1SymSplitE1.l1sx_go; scm). 57: (L1SymSplitE1.l1sx_go; scm). 56: (L1SymSplitE1.l1sx_go; scm).
    55: (L1SymSplitE1.l1sx_go; scm). 54: (L1SymSplitE1.l1sx_go; scm). 53: (L1SymSplitE1.l1sx_go; scm).
    52: (L1SymSplitE1.l1sx_go; scm). 51: (L1SymSplitE1.l1sx_go; scm). 50: (L1SymSplitE1.l1sx_go; scm).
    49: (L1SymSplitE1.l1sx_go; scm). 48: (L1SymSplitE1.l1sx_go; scm). 47: (L1SymSplitE1.l1sx_go; scm).
    46: (L1SymSplitE1.l1sx_go; scm). 45: (L1SymSplitE1.l1sx_go; scm). 44: (L1SymSplitE1.l1sx_go; scm).
    43: (L1SymSplitE1.l1sx_go; scm). 42: (L1SymSplitE1.l1sx_go; scm). 41: (L1SymSplitE1.l1sx_go; scm).
    40: (L1SymSplitE1.l1sx_go; scm). 39: (L1SymSplitE1.l1sx_go; scm). 38: (L1SymSplitE1.l1sx_go; scm).
    37: (L1SymSplitE1.l1sx_go; scm). 36: (L1SymSplitE1.l1sx_go; scm). 35: (L1SymSplitE1.l1sx_go; scm).
    34: (L1SymSplitE1.l1sx_go; scm). 33: (L1SymSplitE1.l1sx_go; scm). 32: (L1SymSplitE1.l1sx_go; scm).
    31: (L1SymSplitE1.l1sx_go; scm). 30: (L1SymSplitE1.l1sx_go; scm). 29: (L1SymSplitE1.l1sx_go; scm).
    28: (L1SymSplitE1.l1sx_go; scm). 27: (L1SymSplitE1.l1sx_go; scm). 26: (L1SymSplitE1.l1sx_go; scm).
    25: (L1SymSplitE1.l1sx_go; scm). 24: (L1SymSplitE1.l1sx_go; scm). 23: (L1SymSplitE1.l1sx_go; scm).
    22: (L1SymSplitE1.l1sx_go; scm). 21: (L1SymSplitE1.l1sx_go; scm). 20: (L1SymSplitE1.l1sx_go; scm).
    19: (L1SymSplitE1.l1sx_go; scm). 18: (L1SymSplitE1.l1sx_go; scm). 17: (L1SymSplitE1.l1sx_go; scm).
    16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm). 14: (L1SymSplitE1.l1sx_go; scm).
    13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm).
    10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm).
    7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm).
    4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_go; scm). 2: (L1SymSplitE1.l1sx_go; scm).
    1: (L1SymSplitE1.l1sx_go; scm).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    exact (dcode_siteA_h_flush_fin regs m0 m s sx idx d1 HB HRC HP HAG HAG0 Hidx Hsx Hd1 Hroom Vdl P11 P15 P31 P13 P16 P17 P2 P12 P5 P30 P8 P19 P22 P23 P29 P27 P10 P6 Ppb Pbinv Pfc Pdl PLB Psn Plen Hbv Hbb Hpd HS' HPB' HD MS MP Csn Csb C40 C16 C5936 C5940 Cpb TL1 TL2 TD1 TD2 HLT' HDT' Tlc Tdc Txl Tbl Txd Tbd SH0 SH1 SH2 SH3 SH4 SH5 SH6 SH7 SH8 SH9 SH10 Hdc Edl Vfc Efc HDTa HDTb HPB0' BS BP BD HSPH' CF0 CF R HR Hfr Hinv Hms).
  - exfalso; lia.
Qed.

(*                case cut (                   ): case 2 of dcode_siteA_h (its `destruct (Z.ltb_spec (16 - arr_get ddl (arr_get dist_code_a ` sentence) as a Section lemma: the
   same statement with the case premise added; the parent's prefix and this case word for word; proof only. *)
Lemma dcode_siteA_h_keep : forall regs m0 m s sx idx d1,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> 0 <= idx < 512 -> 0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  let dc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.dist_code_a idx in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc <= 15 ->
  KREGSA regs sx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw d1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code ->
  let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get dfc dc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc) in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s <= 16 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x77c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x978)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' s2
    /\ (KREGSA R sx /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw d1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dc * 4)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s2)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_dbits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_dbits (-1))
        /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CompressBlk6a_1.CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HADT HAP HAS HDT HDT0 HLBr HLT HLb HPB0 HPBL HRDT HRDTs HRI HRP HRPs HRS HRSs HRTAB HSP47 HSPH HT Hdfc15 Hsn.
  intros regs m0 m s sx idx d1 (HB & HRC & HP & HAG) HAG0 Hidx Hsx Hd1. cbv zeta. intros Hroom Vdl HK P27 P10 P6.
  open_br HB HRC HP HAG HAG0.
  destruct HK as ((P11 & P15 & P31 & P13 & P16 & P17 & P2) & P12 & P5 & P30 & P8 & P19 & P22 & P23 & P29).
  pose proof (dist_code_bound idx) as Hdc.
  assert (Edl : pb ddl (arr_get dist_code_a idx) = arr_get ddl (arr_get dist_code_a idx)) by (apply pb_small; lia).
  pose proof (Hdfc15 (arr_get dist_code_a idx) ltac:(lia)) as Vfc.
  assert (Efc : pb dfc (arr_get dist_code_a idx) = arr_get dfc (arr_get dist_code_a idx)) by (apply pb_small; lia).
  pose proof HDT0 as (HDTa & HDTb). pose proof HPB0 as HPB0'.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HAS5) as BS. pose proof (CompressBlk6a_1.amem_bnd _ _ HAP) as BP.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HADT) as BD.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  unfold sb_room, Buf_size in Hroom.
  intros CF0.
  destruct (Z.ltb_spec (16 - arr_get ddl (arr_get dist_code_a idx)) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - exfalso; lia.
  - run_open 160%nat [false; false; false; false; false; false; false; false; true; false; false; false]
            [RVal (ELit 0); RVal (EApp1 6 (EVar 46)); RVal (ELit 0); RVal (ELit 0);
             RVal (EApp1 4 (EApp1 6 (EVar 46))); RVal (ELit 0); RVal (EVar 36); RVal (EApp1 3 (EApp1 6 (EVar 46)));
             RVal (ELit 0); RVal (EVar 47)]
        (CompressBlk6a_1.KPA ++ [(27, EVar 40); (10, EVar 46); (6, ELit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; 0; SP; 0; idx; ds_bi_buf s] (ds_pending_buf s).
    6: obF_acc_pre. 18: (try symexF_acc; scm). 17: (try symexF_acc; scm). 16: (try symexF_acc; scm).
    15: (try symexF_acc; scm). 14: (try symexF_acc; scm). 13: (try symexF_acc; scm). 12: (try symexF_acc; scm).
    11: (try symexF_acc; scm). 10: (try symexF_acc; scm). 9: (try symexF_acc; scm). 8: (try symexF_acc; scm).
    7: (try symexF_acc; scm). 6: (try symexF_acc; scm). 5: L1SymSplitE1.l1sx_cut_sok.
    14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm).
    11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm).
    8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm).
    5: (L1SymSplitE1.l1sx_go; scm). 4: L1SymSplitE1.l1sx_cut_fb. 14: (L1SymSplitE1.l1sx_go; scm).
    13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm).
    10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm).
    7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm).
    4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_ob_vb; scm). 2: (L1SymSplitE1.l1sx_ob_pins; scm).
    1: L1SymSplitE1.l1sx_cut_sc. 23: (L1SymSplitE1.l1sx_go; scm). 22: (L1SymSplitE1.l1sx_go; scm).
    21: (L1SymSplitE1.l1sx_go; scm). 20: (L1SymSplitE1.l1sx_go; scm). 19: (L1SymSplitE1.l1sx_go; scm).
    18: (L1SymSplitE1.l1sx_go; scm). 17: (L1SymSplitE1.l1sx_go; scm). 16: (L1SymSplitE1.l1sx_go; scm).
    15: (L1SymSplitE1.l1sx_go; scm). 14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm).
    12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm).
    9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm).
    6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_go; scm).
    3: (L1SymSplitE1.l1sx_go; scm). 2: (L1SymSplitE1.l1sx_go; scm). 1: (L1SymSplitE1.l1sx_go; scm).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_keep nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
            split; [bv_keep (25%bv : reg) HR nf|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; fr_weak Hfr).
Qed.

Lemma dcode_siteA_h : forall regs m0 m s sx idx d1,
  CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m0 -> 0 <= idx < 512 -> 0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  let dc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.dist_code_a idx in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc <= 15 ->
  KREGSA regs sx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw d1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw idx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d__dist_code ->
  let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get dfc dc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc) in
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x77c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_compress_block + 0x978)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' s2
    /\ (KREGSA R sx /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw d1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dc * 4)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s2)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_dbits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_extra_dbits (-1))
        /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CompressBlk6a_1.CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)).
Proof using HADT HAP HAS HDT HDT0 HLBr HLT HLb HPB0 HPBL HRDT HRDTs HRI HRP HRPs HRS HRSs HRTAB HSP47 HSPH HT Hdfc15 Hsn.
  (*                case cut: the two cases are dcode_siteA_h_flush / dcode_siteA_h_keep *)
  intros regs m0 m s sx idx d1 HCI HAG0 Hidx Hsx Hd1 dc Hroom Vdl HK P27 P10 P6 s2.
  destruct (Z_lt_le_dec (16 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ddl dc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid s)) as [C|C]; [exact (dcode_siteA_h_flush regs m0 m s sx idx d1 HCI HAG0 Hidx Hsx Hd1 Hroom Vdl HK P27 P10 P6 C) | exact (dcode_siteA_h_keep regs m0 m s sx idx d1 HCI HAG0 Hidx Hsx Hd1 Hroom Vdl HK P27 P10 P6 C)].
Qed.

End Walk.
End FXG.
