(*                      (                  helper line;                          ): D17b/DUAU/Tr2/D6A/InitBlk6a.v, the AU port by the 11-15 Both route: the Both text D17b/Both/D6A/InitBlk6a.v (             , unreplayed, five-pattern guard OK) by the shared bundle                                       +                , then                +                 (byte-identical, 0 REVIEW),            read by hand; built over                     Names and statements kept. Hand changes: RETARGET      rng RNG 65536         -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo). Speed edits (proof only): speedfix_d6a keep_arith, the open-assert form (the ASan r2 InitBlk6a ed.2 symexF_open block), and the RUN SPLIT of ib_restB into ib_seg1A .. ib_seg9A (statement of ib_restB unchanged); each marked inline by a `               ` comment. *)
(*           RETARGET     (                             ), by                1 place(s) where the 11-15 image range [<11-15 addr>, <11-15 addr>) stood in decimal (rng RNG 65536        ) -> the AU image by name: rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo). *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                             1 border Require(s) re-pointed at the twin's D17b/ texts, 12 line(s) changed; nothing else differs *)
(* b4 (seat of             ): init_block's walk on the both image, made by                             from the ASan text and the path tool's EVENTS files. What the both code changes (both-patched.dis l.128158-      ): the loop's head f + 0x44 and exit f + 0x80; other loop registers (IREGSA below); NO call of __asan_memset: the four scalars are plain stores, so the ASan text's ib_unrollA and ib_tailA are ONE lemma here, ib_restB (the loop's exit to the return). The premises about memset stay, unused; the contract is unchanged. The other comments are the ASan text's. *)
(* reloc14 3924e93f2aadd3e34296df25374addb8 *)
(* unit-d            (ASan trees.c,           /       ): init_block on the dsl ASan image in the footprint form, part 1:
   the prologue (a 16-byte frame that saves ra, the shadow base) and the shadow-checked loop that zeroes dyn_ltree's
   286 Freq fields. D6U/TrSmall6u's ib_pro / zstep1 / zloop re-run through E1/SymEx2F's symexF with TrSmallF6a's
   footprint hook. The frame is 16 bytes plus __asan_memset's stack window (AM_STK), which init_block's tail calls.
   r1 (unit-d, S17): the shadow base's GOT slot / variable and __asan_memset's address through AddrA's names (the
   same numerals at set 16), not typed. REPLACE on 65396b06. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.   (*                       's open-assert closers, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmall6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrInitApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrAlign6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a.
(*                   (s3's ask, board       ): TrStored6aB was required here only for mem_inv_agreeA; the lemma has
   a local copy below, so init_block (and _tr_init, D6A/TrInit6a) no longer wait for _tr_stored_block's walk *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TrSmall6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** mem_inv across a change of bytes that were there (TrStored6aB.mem_inv_agreeA's statement and proof) *)
Lemma mem_inv_agreeA : forall (Fc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (m m' : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out Fc m m' ->
  (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges Fc (bv_unsigned x) -> m x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m'.
Proof.
  intros Fc m m' Hinv Hag Hm a b Ha.
  destruct (m a) eqn:E.
  - exact (Hinv a b0 E).
  - exfalso. assert (Hn : ~ in_franges Fc (bv_unsigned a)) by (intro H; exact (Hm a H E)).
    rewrite (Hag a Hn), E in Ha. discriminate.
Qed.

Section WalkIB.
Variables (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (PBL : Z) (ra : word) (sp : Z) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p).
Local Abbreviation BRm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL).
(* init_block's own writes: the state and its 16-byte frame *)
Local Abbreviation GIF := ([(S, 5968); (sp - 16, 16)] : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges).

Hypothesis Hret : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra.
Hypothesis HLb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BRH F S p PBL.
Hypothesis HFS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges F S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Hypothesis HUB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.
Hypothesis HSB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem.
Hypothesis HSS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Hypothesis HAS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Hypothesis HCF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.call_frame F mem S PB PBL sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrInitApi6a.IB_FRAME6a.
Hypothesis HSPH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrInitApi6a.IB_FRAME6a <= sp.
Hypothesis HSP47 : sp <= 2 ^ 47.
Hypothesis HRI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
Hypothesis HRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrInitApi6a.IB_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrInitApi6a.IB_FRAME6a.
Hypothesis HRS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Hypothesis HRSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE)).

Lemma HRF' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 16) 16.
Proof. eapply rng_sub; [exact HRF | unfold IB_FRAME6a, Callee6a.AM_STK; lia | unfold IB_FRAME6a, Callee6a.AM_STK; lia]. Qed.
Lemma HRS' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968.
Proof. exact HRS. Qed.
Lemma HRSd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRSs]. Qed.

(* the state's shadow is not among init_block's writes: it holds in every memory that agrees with the entry one
   outside the state and the frame *)
Lemma shz0_GI : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Proof.
  intros m Hag. eapply (shz0_agree s6a_segs GIF mem m); [exact Hag | | exact HSS].
  pose proof HCF as (Hk & _ & _ & HdS & _). pose proof HLb as (HS' & _).
  pose proof HAS as HA. unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in *.
  unfold amem_rng, SHB, HIGHMEM_LO in HA, HSPH.
  intros x Hx Hin. unfold nshz, shadow_of, SHB in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  assert (D0 : 0 <= (S + 5968 - 1) / 8 - S / 8 + 1) by (pose proof (Z.div_le_mono S (S + 5968 - 1) 8 ltac:(lia) ltac:(lia)); lia).
  rewrite Z2Nat.id in Hx by exact D0.
  cbn [in_franges] in Hin.
  change (2 ^ 47) with 140737488355328 in *. Z.div_mod_to_equations. lia.
Qed.

(* each access of the walk, in its object's rng fact (TrSmallF6a's hook, without the pending buffer) *)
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
Local Ltac acc_by H := eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (?X / 2 ^ 3 + _), _) => eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ HRSd); [reflexivity | lia | div_lia0]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
      | context [S] => acc_by HRS'
      | _ => acc_by HRI
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ => rewrite H; f_equal; lia end
            | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc ].

Definition ibC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block + 0x44)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block + 0x80))] [].
Definition ibVB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds := [(32%nat, 2 ^ 63); (33%nat, 300); (34%nat, 2 ^ 63); (35%nat, 300); (36%nat, 2 ^ 64)].

Local Ltac run fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in ibVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    symexF s6a_segs ibC fuel dirs rdv pinsv vbv NoRegions pv NoVals F0 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(*           (proof only): the ASan r2 InitBlk6a ed.2's open-assert block, l.175-250 word for word *)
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
Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_open fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in ibVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    symexF_open s6a_segs ibC fuel dirs rdv pinsv vbv NoRegions pv NoVals F0 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.

Local Ltac lreg HR :=
  let A := fresh "A" in
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?r = _ =>
    symex_reg HR r as A; rewrite A;
    first [reflexivity | assumption | f_equal; lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_u; reflexivity | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_u; assumption]
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity.

(* the loop's registers at its head, k fields done *)
(* b4, the both image (both-patched.dis l.128161-      ): a0 = S + 5900, a1 = S, a2 = S + 2504, a5 = the shadow base,
   a4 = 4 * k (the byte index), a6 = S + 212, a7 = ~(S + 212) (UBSan's pointer-overflow check, l.128176), t0 = 1144
   (the loop's bound, 4 * 286) *)
Definition IREGSA (R : bvmap 5 word) (k : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5900) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2504) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (4 * k) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 212) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor (S + 212) (-1))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1144 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp - 16) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ra.
Definition IPINSA : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5900)); (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32); (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2504)); (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33) 2); (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 212)); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 212)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1)));
   (5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1144); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34)].
Local Ltac ltregs HR := unfold IREGSA; repeat split; lreg HR.
(* the registers a step may change: the caller-saved ones, ra (the memset call) and sp *)
Definition IB_CH : list reg := [1; 2; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
Local Ltac frch H1 H2 := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (H2 r Hr); exact (H1 r Hr).
(* TrSmallF6a's register frame, by enumerating the registers *)
Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in x _ = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr RA x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr RA r = _ |- _ => rewrite H end ]
      end ]).
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.reg_enum r) as E; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr; cbn; reflexivity]] |]); destruct E.

(* the prologue: the frame's ra store, the shadow base, the loop's registers *)
Lemma ib_proA : forall regs m s,
  BRm m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrInitApi6a.IB_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrInitApi6a.IB_FRAME6a ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp ->
  exists R m1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block + 0x44)) : word) m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ BRm m1 s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m1 /\ IREGSA R 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -8)) 8 = Some (Z_to_le_bytes 8 (bv_unsigned ra))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r IB_CH = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  intros regs m s HB Hag HSBm HMF P10 P1 P2.
  unfold mapped, IB_FRAME6a, Callee6a.AM_STK in HMF.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP). unfold mapped, IB_FRAME6a, Callee6a.AM_STK in Hmapf, Hk, HsubF, HdS, HdP.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH. unfold dsl_SIZE in HdS.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS', HSPH.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  destruct (shbase_cells s6a_segs m HSBm) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs m (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs m (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  run 22%nat [false] [RVal (ELit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880)] [(10, EVar 32); (2, EVar 34)] [S; 0; sp; 0].
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [| split; [| split; [ltregs HR | split; [| fr_weak Hfr]]]]
  end.
  - apply (BR_st_other _ _ _ _ F mem0 S p PBL HLb m s (sp + -8) _ HB); rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE;
      try lia.
    intros x Hx. apply HsubF. lia.
  - apply agree_out_wbytes; [exact Hag | lia | rewrite length_Z_to_le_bytes; lia |].
    apply sub_franges_later. apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia.
  - rewrite P1. replace (zw (sp + -8)) with (zw (sp + -8 + Z.of_nat 0)) at 2 by (f_equal; lia).
    rewrite rdn_wbytes_sub by lia. cbn [skipn]. rewrite firstn_all2; [reflexivity | cbn; lia].
Qed.

(* one trip of dyn_ltree's loop: the shadow check, Freq[k] = 0, the next head (or, after the last field, the unrolled
   part at +0x70) *)
Lemma zstep1A : forall regs m s (k : nat),
  BRm m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m -> Z.of_nat k < 286 -> IREGSA regs (Z.of_nat k) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block + 0x44)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if Z.of_nat k + 1 =? 286 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block + 0x80)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block + 0x44)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ BRm m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_tree_fc s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_fc s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TL) (Z.of_nat k) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 0)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m' /\ IREGSA R (Z.of_nat k + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(S, 5968)] m m'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r IB_CH = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  intros regs m s k HB Hag Hk HI. pose proof HI as (P10 & P11 & P12 & P15 & P14 & P16 & P17 & P5 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  assert (FIN : forall R (pc : word) a,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block + 0x44)) : word) m s6a_rom)
            (mkst R pc (wbytes m (zw a) (Z_to_le_bytes 2 0)) s6a_rom) ->
    a = S + 212 + 4 * Z.of_nat k -> IREGSA R (Z.of_nat k + 1) ->
    (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r) ->
    exists R' m',
      mstepsF s6a_segs RNG (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block + 0x44)) : word) m s6a_rom) (mkst R' pc m' s6a_rom)
      /\ BRm m' (set_tree_fc s TL (arr_set (tree_fc s TL) (Z.of_nat k) (wrap16 0)))
      /\ agree_out GIF mem m' /\ IREGSA R' (Z.of_nat k + 1) /\ agree_out [(S, 5968)] m m'
      /\ (forall r : reg, reg_in r IB_CH = false -> getr R' r = getr regs r)).
  { intros R pc a Hms -> QI QF. exists R, (wbytes m (zw (S + 212 + 4 * Z.of_nat k)) (Z_to_le_bytes 2 0)).
    split; [exact Hms|]. split; [| split; [| split; [exact QI | split; [| exact QF]]]].
    - change (S + 212) with (S + toff TL). apply (BR_st_fc _ _ _ _ F mem0 S p PBL HLb HFS); [exact HB | cbn; lia].
    - apply agree_out_wbytes; [exact Hag | lia | rewrite length_Z_to_le_bytes; lia |].
      apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia.
    - apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia. }
  destruct (Z.eqb_spec (Z.of_nat k + 1) 286) as [E|NE].
  - run 14%nat [false; false; false] [RVal (ELit 0)] IPINSA [S; Z.of_nat k; sp - 16; 0].
    lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ (wbytes _ (zw ?a) _) _) =>
      apply (FIN R _ a Hms); [lia | ltregs HR | fr_weak Hfr] end.
  - run 13%nat [false; false; true] [RVal (ELit 0)] IPINSA [S; Z.of_nat k; sp - 16; 0].
    lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ (wbytes _ (zw ?a) _) _) =>
      apply (FIN R _ a Hms); [lia | ltregs HR | fr_weak Hfr] end.
Qed.

(* the loop: j trips from field k to the last *)
Lemma zloopA : forall j (k : nat) regs m s,
  (Z.of_nat k + Z.of_nat j = 286)%Z -> (0 < j)%nat ->
  BRm m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrSmall6u.zst s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TL k) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m -> IREGSA regs (Z.of_nat k) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block + 0x44)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block + 0x80)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ BRm m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrSmall6u.zst s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TL (k + j)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m' /\ IREGSA R 286 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(S, 5968)] m m'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r IB_CH = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  induction j as [|j IH]; intros k regs m s Hkj Hj HB Hag HI; [lia|].
  destruct (zstep1A regs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrSmall6u.zst s TL k) k HB Hag ltac:(lia) HI)
    as (R1 & m1 & Hms1 & HB1 & Hag1 & HI1 & HS1 & HF1).
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrSmall6u.zst_S in HB1.
  destruct (Z.eqb_spec (Z.of_nat k + 1) 286) as [E|NE].
  - exists R1, m1. split; [exact Hms1|]. split; [replace (k + Datatypes.S j)%nat with (Datatypes.S k) by lia; exact HB1|].
    split; [exact Hag1|]. rewrite E in HI1. split; [exact HI1 | split; [exact HS1 | exact HF1]].
  - destruct (IH (Datatypes.S k) R1 m1 s ltac:(lia) ltac:(lia) HB1 Hag1
                ltac:(replace (Z.of_nat (Datatypes.S k)) with (Z.of_nat k + 1) by lia; exact HI1))
      as (R2 & m2 & Hms2 & HB2 & Hag2 & HI2 & HS2 & HF2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [replace (k + Datatypes.S j)%nat with (Datatypes.S k + j)%nat by lia; exact HB2|].
    split; [exact Hag2|]. split; [exact HI2 | split; [eapply agree_out_trans; [exact HS1 | exact HS2] | frch HF1 HF2]].
Qed.

(* the unrolled part: dyn_dtree's 30 and bl_tree's 19 Freq fields, END_BLOCK's, sym_next, each behind a shadow check,
   up to the call of __asan_memset *)
Lemma BR_st_fc_atA : forall m s t i v a,
  BRm m s -> 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize t -> a = S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff t + 4 * i ->
  BRm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) (Z_to_le_bytes 2 v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_tree_fc s t (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_fc s t) i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 v))).
Proof. intros m s t i v a HB Hi ->. apply (BR_st_fc _ _ _ _ F mem0 S p PBL HLb HFS); assumption. Qed.

(* D6U/TrSmall6u's ib_zero_step / ib_fwd over BR6a: the zeroed fields as zst steps, END_BLOCK's Freq, sym_next *)
Local Ltac ib_zero_step M1 t c base :=
  lazymatch goal with
  | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR _ _ _ _ ?F ?mem0 ?S ?p ?PBL M1 ?s1 |- _ =>
      lazymatch s1 with
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrSmall6u.zst _ t _ => idtac
      | _ => rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrSmall6u.zst_0 s1 t) in H1
      end
  end;
  lazymatch goal with
  | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR _ _ _ _ ?F ?mem0 ?S ?p ?PBL M1 ?s1 |- _ =>
      lazymatch s1 with
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrSmall6u.zst ?b t ?k =>
          let H2 := fresh "HBR" in
          let i := eval vm_compute in ((c - base) / 4)%Z in
          lazymatch goal with
          | H : context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) (Z_to_le_bytes 2 ?v)] |- _ =>
              pose proof (BR_st_fc_atA M1 s1 t i v a H1 ltac:(cbn; lia) ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff]; lia)) as H2
          end;
          rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrSmall6u.zst_S' b t k i ltac:(reflexivity)) in H2; clear H1
      end
  end.
Local Ltac ib_fwd HB M :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) (Z_to_le_bytes ?w ?v) =>
      ib_fwd HB M1;
      let c := lazymatch a with S + ?c1 + ?c2 => eval vm_compute in (c1 + c2)%Z | S + ?c1 => c1 end in
      let cz := eval vm_compute in (Z.leb 2504 c && Z.ltb c 2624)%bool in
      lazymatch cz with
      | true => ib_zero_step M1 TD c 2504%Z
      | false =>
      let cb := eval vm_compute in (Z.leb 2748 c && Z.ltb c 2824)%bool in
      lazymatch cb with
      | true => ib_zero_step M1 TB c 2748%Z
      | false =>
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR _ _ _ _ ?F ?mem0 ?S ?p ?PBL M1 ?s1 |- _ =>
          let H2 := fresh "HBR" in
          lazymatch c with
          | 5900 => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_st_sym_next _ _ _ _ F mem0 S p PBL HLb HFS M1 s1 v H1) as H2
          | 5912 => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_st_opt_len _ _ _ _ F mem0 S p PBL HLb HFS M1 s1 v H1) as H2
          | 5920 => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_st_static_len _ _ _ _ F mem0 S p PBL HLb HFS M1 s1 v H1) as H2
          | 5928 => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_st_matches _ _ _ _ F mem0 S p PBL HLb HFS M1 s1 v H1) as H2
          | 1236 => pose proof (BR_st_fc_atA M1 s1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TL 256 v a H1 ltac:(cbn; lia) ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff]; lia)) as H2
          end;
          clear H1
      end end end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.

(* b4, the both image: the state after the loop's exit to the return, in the order of the both code's stores
   (both-patched.dis l.128196-      ): dyn_dtree's 30 and bl_tree's 19 Freq fields, END_BLOCK's Freq, static_len,
   opt_len, matches, sym_next *)
Definition ib_fin (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state :=
  let s3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrSmall6u.zst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrSmall6u.zst s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TD 30) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TB 19 in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_sym_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_matches (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_opt_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_static_len
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_tree_fc s3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_fc s3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TL) 256 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 1))) 0) 0) 0) 0.

(* the four scalars in the model's order (TrSmall6u.init_block_eq6u's) *)
Lemma ib_fin_eq : forall X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_sym_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_matches (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_opt_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_static_len X 0) 0) 0) 0
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_matches (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_static_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_opt_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_sym_next X 0) 0) 0) 0.
Proof. intros X. destruct X; reflexivity. Qed.

Definition DRR : list bool := repeat false 102.
Definition RDR : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0)) 54 ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36)].

(* from the loop's exit to the return: the 54 stores, each behind a shadow check, then ra from the frame *)
(*           (     RUN SPLIT, proof only; after            's ASan InitBlk6a ed.2, re-derived for the AU / Both code,
                       ): ib_restB's one 422-instruction run as 8 SEGMENT lemmas at field starts (the scratch registers
   a3 / a4 / a7 dead there; dyn_dtree 30 = 6 + 6 + 6 + 6 + 6 fields, bl_tree 7 + 6 + 5) and ib_seg9A (= ib_restB's own
   statement and proof from + 0x674: bl_tree's field 18, dyn_ltree[256]'s Freq, the four scalars, the return). IREGSB = the
   registers the rest reads (a0 a1 a2 a5 a6 sp) and ra; IREGSC = IREGSB and a3 = bl_tree's base (the bl_tree checks'
   pointer bound). ib_restB's statement is unchanged; it is their composition. *)
Definition IREGSB (R : bvmap 5 word) : Prop :=
  getr R 10 = zw (S + 5900) /\ getr R 11 = zw S /\ getr R 12 = zw (S + 2504) /\ getr R 15 = zw 2147450880
  /\ getr R 16 = zw (S + 212) /\ getr R 2 = zw (sp - 16) /\ getr R 1 = ra.
Definition IREGSC (R : bvmap 5 word) : Prop := IREGSB R /\ getr R 13 = zw (S + 2748).
Definition IPINSB : list (Z * expr) :=
  [(10, EAdd (EVar 32) (ELit 5900)); (11, EVar 32); (12, EAdd (EVar 32) (ELit 2504)); (15, ELit 2147450880);
   (16, EAdd (EVar 32) (ELit 212)); (2, EVar 33)].
Definition IPINSC : list (Z * expr) := IPINSB ++ [(13, EAdd (EVar 32) (ELit 2748))].
Definition ibVBB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 64)].

Definition ib1C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAU.f_init_block + 0x13c))] [].
Definition ib2C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAU.f_init_block + 0x1fc))] [].
Definition ib3C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAU.f_init_block + 0x2bc))] [].
Definition ib4C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAU.f_init_block + 0x37c))] [].
Definition ib5C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAU.f_init_block + 0x434))] [].
Definition ib6C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAU.f_init_block + 0x514))] [].
Definition ib7C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAU.f_init_block + 0x5d4))] [].
Definition ib8C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAU.f_init_block + 0x674))] [].

Local Ltac run_segB C fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in ibVBB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom)
      R HR Hfr Hms
  end.

Lemma ib_seg1A : forall regs m s,
  BRm m (s) -> agree_out GIF mem m -> IREGSB regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_init_block + 0x80)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAU.f_init_block + 0x13c)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst s TD 6) /\ agree_out GIF mem m' /\ IREGSB R
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as (P10 & P11 & P12 & P15 & P16 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib1C 56%nat (repeat false 12) (repeat (RVal (ELit 0)) 6) IPINSB [S; sp - 16].
  6: (obF_acc; scm).
  5: (L1SymSplitE1.l1sx_ob_sok; scm).
  4: (L1SymSplitE1.l1sx_ob_fb; scm).
  3: (L1SymSplitE1.l1sx_ob_vb; scm).
  2: (L1SymSplitE1.l1sx_ob_pins; scm).
  1: (L1SymSplitE1.l1sx_ob_sc; scm).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      ib_fwd HB M; exists R, M; split; [exact Hms|]; clear Hms;
      split; [lazymatch goal with H : BR _ _ _ _ _ _ _ _ _ M _ |- _ => exact H end|];
      split; [| split; [unfold IREGSB; repeat split; lreg HR | split; [| fr_weak Hfr]]]
  end.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

Lemma ib_seg2A : forall regs m s,
  BRm m (TrSmall6u.zst s TD 6) -> agree_out GIF mem m -> IREGSB regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_init_block + 0x13c)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAU.f_init_block + 0x1fc)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst s TD 12) /\ agree_out GIF mem m' /\ IREGSB R
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as (P10 & P11 & P12 & P15 & P16 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib2C 56%nat (repeat false 12) (repeat (RVal (ELit 0)) 6) IPINSB [S; sp - 16].
  6: (obF_acc; scm).
  5: (L1SymSplitE1.l1sx_ob_sok; scm).
  4: (L1SymSplitE1.l1sx_ob_fb; scm).
  3: (L1SymSplitE1.l1sx_ob_vb; scm).
  2: (L1SymSplitE1.l1sx_ob_pins; scm).
  1: (L1SymSplitE1.l1sx_ob_sc; scm).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      ib_fwd HB M; exists R, M; split; [exact Hms|]; clear Hms;
      split; [lazymatch goal with H : BR _ _ _ _ _ _ _ _ _ M _ |- _ => exact H end|];
      split; [| split; [unfold IREGSB; repeat split; lreg HR | split; [| fr_weak Hfr]]]
  end.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

Lemma ib_seg3A : forall regs m s,
  BRm m (TrSmall6u.zst s TD 12) -> agree_out GIF mem m -> IREGSB regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_init_block + 0x1fc)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAU.f_init_block + 0x2bc)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst s TD 18) /\ agree_out GIF mem m' /\ IREGSB R
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as (P10 & P11 & P12 & P15 & P16 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib3C 56%nat (repeat false 12) (repeat (RVal (ELit 0)) 6) IPINSB [S; sp - 16].
  6: (obF_acc; scm).
  5: (L1SymSplitE1.l1sx_ob_sok; scm).
  4: (L1SymSplitE1.l1sx_ob_fb; scm).
  3: (L1SymSplitE1.l1sx_ob_vb; scm).
  2: (L1SymSplitE1.l1sx_ob_pins; scm).
  1: (L1SymSplitE1.l1sx_ob_sc; scm).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      ib_fwd HB M; exists R, M; split; [exact Hms|]; clear Hms;
      split; [lazymatch goal with H : BR _ _ _ _ _ _ _ _ _ M _ |- _ => exact H end|];
      split; [| split; [unfold IREGSB; repeat split; lreg HR | split; [| fr_weak Hfr]]]
  end.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

Lemma ib_seg4A : forall regs m s,
  BRm m (TrSmall6u.zst s TD 18) -> agree_out GIF mem m -> IREGSB regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_init_block + 0x2bc)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAU.f_init_block + 0x37c)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst s TD 24) /\ agree_out GIF mem m' /\ IREGSB R
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as (P10 & P11 & P12 & P15 & P16 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib4C 56%nat (repeat false 12) (repeat (RVal (ELit 0)) 6) IPINSB [S; sp - 16].
  6: (obF_acc; scm).
  5: (L1SymSplitE1.l1sx_ob_sok; scm).
  4: (L1SymSplitE1.l1sx_ob_fb; scm).
  3: (L1SymSplitE1.l1sx_ob_vb; scm).
  2: (L1SymSplitE1.l1sx_ob_pins; scm).
  1: (L1SymSplitE1.l1sx_ob_sc; scm).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      ib_fwd HB M; exists R, M; split; [exact Hms|]; clear Hms;
      split; [lazymatch goal with H : BR _ _ _ _ _ _ _ _ _ M _ |- _ => exact H end|];
      split; [| split; [unfold IREGSB; repeat split; lreg HR | split; [| fr_weak Hfr]]]
  end.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

Lemma ib_seg5A : forall regs m s,
  BRm m (TrSmall6u.zst s TD 24) -> agree_out GIF mem m -> IREGSB regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_init_block + 0x37c)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAU.f_init_block + 0x434)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst s TD 30) /\ agree_out GIF mem m' /\ IREGSB R
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as (P10 & P11 & P12 & P15 & P16 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib5C 56%nat (repeat false 11) (repeat (RVal (ELit 0)) 6) IPINSB [S; sp - 16].
  6: (obF_acc; scm).
  5: (L1SymSplitE1.l1sx_ob_sok; scm).
  4: (L1SymSplitE1.l1sx_ob_fb; scm).
  3: (L1SymSplitE1.l1sx_ob_vb; scm).
  2: (L1SymSplitE1.l1sx_ob_pins; scm).
  1: (L1SymSplitE1.l1sx_ob_sc; scm).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      ib_fwd HB M; exists R, M; split; [exact Hms|]; clear Hms;
      split; [lazymatch goal with H : BR _ _ _ _ _ _ _ _ _ M _ |- _ => exact H end|];
      split; [| split; [unfold IREGSB; repeat split; lreg HR | split; [| fr_weak Hfr]]]
  end.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

Lemma ib_seg6A : forall regs m s,
  BRm m (TrSmall6u.zst s TD 30) -> agree_out GIF mem m -> IREGSB regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_init_block + 0x434)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAU.f_init_block + 0x514)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst (TrSmall6u.zst s TD 30) TB 7) /\ agree_out GIF mem m' /\ IREGSC R
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as (P10 & P11 & P12 & P15 & P16 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib6C 64%nat (repeat false 14) (repeat (RVal (ELit 0)) 7) IPINSB [S; sp - 16].
  6: (obF_acc; scm).
  5: (L1SymSplitE1.l1sx_ob_sok; scm).
  4: (L1SymSplitE1.l1sx_ob_fb; scm).
  3: (L1SymSplitE1.l1sx_ob_vb; scm).
  2: (L1SymSplitE1.l1sx_ob_pins; scm).
  1: (L1SymSplitE1.l1sx_ob_sc; scm).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      ib_fwd HB M; exists R, M; split; [exact Hms|]; clear Hms;
      split; [lazymatch goal with H : BR _ _ _ _ _ _ _ _ _ M _ |- _ => exact H end|];
      split; [| split; [unfold IREGSC, IREGSB; repeat split; lreg HR | split; [| fr_weak Hfr]]]
  end.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

Lemma ib_seg7A : forall regs m s,
  BRm m (TrSmall6u.zst (TrSmall6u.zst s TD 30) TB 7) -> agree_out GIF mem m -> IREGSC regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_init_block + 0x514)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAU.f_init_block + 0x5d4)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst (TrSmall6u.zst s TD 30) TB 13) /\ agree_out GIF mem m' /\ IREGSC R
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as ((P10 & P11 & P12 & P15 & P16 & P2 & P1) & P13).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib7C 56%nat (repeat false 12) (repeat (RVal (ELit 0)) 6) IPINSC [S; sp - 16].
  6: (obF_acc; scm).
  5: (L1SymSplitE1.l1sx_ob_sok; scm).
  4: (L1SymSplitE1.l1sx_ob_fb; scm).
  3: (L1SymSplitE1.l1sx_ob_vb; scm).
  2: (L1SymSplitE1.l1sx_ob_pins; scm).
  1: (L1SymSplitE1.l1sx_ob_sc; scm).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      ib_fwd HB M; exists R, M; split; [exact Hms|]; clear Hms;
      split; [lazymatch goal with H : BR _ _ _ _ _ _ _ _ _ M _ |- _ => exact H end|];
      split; [| split; [unfold IREGSC, IREGSB; repeat split; lreg HR | split; [| fr_weak Hfr]]]
  end.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

Lemma ib_seg8A : forall regs m s,
  BRm m (TrSmall6u.zst (TrSmall6u.zst s TD 30) TB 13) -> agree_out GIF mem m -> IREGSC regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_init_block + 0x5d4)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrAU.f_init_block + 0x674)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst (TrSmall6u.zst s TD 30) TB 18) /\ agree_out GIF mem m' /\ IREGSC R
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as ((P10 & P11 & P12 & P15 & P16 & P2 & P1) & P13).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib8C 48%nat (repeat false 10) (repeat (RVal (ELit 0)) 5) IPINSC [S; sp - 16].
  6: (obF_acc; scm).
  5: (L1SymSplitE1.l1sx_ob_sok; scm).
  4: (L1SymSplitE1.l1sx_ob_fb; scm).
  3: (L1SymSplitE1.l1sx_ob_vb; scm).
  2: (L1SymSplitE1.l1sx_ob_pins; scm).
  1: (L1SymSplitE1.l1sx_ob_sc; scm).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      ib_fwd HB M; exists R, M; split; [exact Hms|]; clear Hms;
      split; [lazymatch goal with H : BR _ _ _ _ _ _ _ _ _ M _ |- _ => exact H end|];
      split; [| split; [unfold IREGSC, IREGSB; repeat split; lreg HR | split; [| fr_weak Hfr]]]
  end.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  -
    repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

(* the tail from + 0x674 to the return: ib_restB's own statement and proof, one segment (              ) *)
Lemma ib_seg9A : forall regs m s,
  BRm m (TrSmall6u.zst (TrSmall6u.zst s TD 30) TB 18) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m -> IREGSC regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -8)) 8 = Some (Z_to_le_bytes 8 (bv_unsigned ra)) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block + 0x674)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ BRm m' (ib_fin s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ra
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r IB_CH = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  intros regs m s HB Hag HI Hra. pose proof HI as ((P10 & P11 & P12 & P15 & P16 & P2 & P1) & P13).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  pose proof (u64_range ra) as URA.
  assert (Hra' : rdn s6a_segs m (zw (sp - 16 + 8)) 8 = Some (Z_to_le_bytes 8 (bv_unsigned ra)))
    by (replace (sp - 16 + 8) with (sp + -8) by lia; exact Hra).
  run_segB ibC 50%nat (repeat false 7) (repeat (RVal (ELit 0)) 6 ++ [RVal (EVar 34)]) IPINSB
    [S; sp - 16; bv_unsigned ra].
  (*                 the six open asserts, one sentence each (ASan ed.2 order) *)
  6: (obF_acc; scm).
  5: (L1SymSplitE1.l1sx_ob_sok; scm).
  4: (L1SymSplitE1.l1sx_ob_fb; scm).
  3: (L1SymSplitE1.l1sx_ob_vb; scm).
  2: (L1SymSplitE1.l1sx_ob_pins; scm).
  1: (L1SymSplitE1.l1sx_ob_sc; scm).
  all: try lia.
  all: try (match goal with |- exists bs : list byte, _ =>
             exists (Z_to_le_bytes 8 (bv_unsigned ra)); split; [exact Hra'|];
             rewrite bytes_le_to_Z_of_Z; apply Z.mod_small; change (8 * Z.of_nat 8) with 64; lia end).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      (* ret masks bit 0: ret_ok says that leaves ra *)
      assert (ER : zw (Z.land (bv_unsigned ra) (-2)) = ra)
        by (transitivity (v_jalr ra 0); [unfold v_jalr, jalr_tgtZ; rewrite Z.add_0_r; reflexivity | exact Hret]);
      ib_fwd HB M; exists R, M; split; [rewrite <- ER; exact Hms|]; clear Hms;
      split; [unfold ib_fin; cbv zeta; lazymatch goal with H : BR _ _ _ _ _ _ _ _ _ M _ |- _ => exact H end|];
      split; [| split; [lreg HR | split; [symex_reg HR (1%bv : reg) as A1; rewrite A1; first [reflexivity | apply zw_u]
                                         | fr_weak Hfr]]]
  end.
  repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
  exact Hag.
Qed.

Lemma ib_restB : forall regs m s,
  BRm m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m -> IREGSA regs 286 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -8)) 8 = Some (Z_to_le_bytes 8 (bv_unsigned ra)) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block + 0x80)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ BRm m' (ib_fin s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GIF mem m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ra
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r IB_CH = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  (*                (proof only): the 11-15 run as the composition of ib_seg1A .. ib_seg9A above *)
  intros regs m s HB Hag HI Hra.
  assert (HIB : IREGSB regs).
  { destruct HI as (P10 & P11 & P12 & P15 & P14 & P16 & P17 & P5 & P2 & P1). unfold IREGSB. repeat split; assumption. }
  destruct (ib_seg1A regs m s HB Hag HIB) as (R1 & m1 & Hms1 & HB1 & Hag1 & HI1 & HS1 & HF1).
  destruct (ib_seg2A R1 m1 s HB1 Hag1 HI1) as (R2 & m2 & Hms2 & HB2 & Hag2 & HI2 & HS2 & HF2).
  destruct (ib_seg3A R2 m2 s HB2 Hag2 HI2) as (R3 & m3 & Hms3 & HB3 & Hag3 & HI3 & HS3 & HF3).
  destruct (ib_seg4A R3 m3 s HB3 Hag3 HI3) as (R4 & m4 & Hms4 & HB4 & Hag4 & HI4 & HS4 & HF4).
  destruct (ib_seg5A R4 m4 s HB4 Hag4 HI4) as (R5 & m5 & Hms5 & HB5 & Hag5 & HI5 & HS5 & HF5).
  destruct (ib_seg6A R5 m5 s HB5 Hag5 HI5) as (R6 & m6 & Hms6 & HB6 & Hag6 & HI6 & HS6 & HF6).
  destruct (ib_seg7A R6 m6 s HB6 Hag6 HI6) as (R7 & m7 & Hms7 & HB7 & Hag7 & HI7 & HS7 & HF7).
  destruct (ib_seg8A R7 m7 s HB7 Hag7 HI7) as (R8 & m8 & Hms8 & HB8 & Hag8 & HI8 & HS8 & HF8).
  assert (HS : agree_out [(S, 5968)] m m8) by (eapply agree_out_trans; [exact HS1|]; eapply agree_out_trans; [exact HS2|]; eapply agree_out_trans; [exact HS3|]; eapply agree_out_trans; [exact HS4|]; eapply agree_out_trans; [exact HS5|]; eapply agree_out_trans; [exact HS6|]; eapply agree_out_trans; [exact HS7|]; exact HS8).
  assert (Hra8 : rdn s6a_segs m8 (zw (sp + -8)) 8 = Some (Z_to_le_bytes 8 (bv_unsigned ra))).
  { pose proof HCF as (_ & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in HdS.
    assert (SPR : 8 <= sp <= 2 ^ 47)
      by (pose proof HSPH as HSPH'; unfold IB_FRAME6a, Callee6a.AM_STK, HIGHMEM_LO in HSPH'; pose proof HSP47; lia).
    rewrite (rdn_agree_out s6a_segs [(S, 5968)] m m8 (sp + -8) 8 HS); [exact Hra| | lia | lia].
    intros x Hx [Hin | []]. lia. }
  destruct (ib_seg9A R8 m8 s HB8 Hag8 HI8 Hra8) as (R9 & m9 & Hms9 & HB9 & Hag9 & Q2 & Q1 & HF9).
  exists R9, m9.
  split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|]; eapply mstepsF_trans; [exact Hms3|]; eapply mstepsF_trans; [exact Hms4|]; eapply mstepsF_trans; [exact Hms5|]; eapply mstepsF_trans; [exact Hms6|]; eapply mstepsF_trans; [exact Hms7|]; eapply mstepsF_trans; [exact Hms8|]; exact Hms9|].
  split; [exact HB9|]. split; [exact Hag9|]. split; [exact Q2|]. split; [exact Q1|].
  intros r Hr. rewrite (HF9 r Hr), (HF8 r Hr), (HF7 r Hr), (HF6 r Hr), (HF5 r Hr), (HF4 r Hr), (HF3 r Hr), (HF2 r Hr), (HF1 r Hr). reflexivity.
Qed.

(* ---- the tail: __asan_memset(S + 5912, 0, 20) for opt_len / static_len / matches, then the return ---- *)
Hypothesis AMEMSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memset_run6aFk.
Hypothesis HRT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mem.
Hypothesis HMI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem.
Hypothesis HSTK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem (sp - 16) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
Hypothesis HRWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.rwin mem S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Hypothesis HWSR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Hypothesis HNI : forall x, S <= x < S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI).
Hypothesis HMS0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped mem S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.

(* BR across a change inside F that misses the state and the pending buffer *)
Lemma BR_winA : forall m m' s G,
  BRm m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out G m m' -> (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges G x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges G S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges G PB PBL -> (forall x, m x <> None -> m' x <> None) -> BRm m' s.
Proof.
  intros m m' s G (A & B & C & D & E & H & I & J & K) Hag HGF HdS HdP Hgr.
  pose proof HLb as (HS & HPB & _). unfold dsl_SIZE in *.
  assert (Dsub : forall a n, S <= a -> a + n <= S + 5968 -> disj_franges G a n).
  { intros a n H1 H2 x Hx. apply HdS. lia. }
  unfold BR. split; [eapply dsl_scalars_agree; [exact A | exact Hag | exact HdS | lia | unfold dsl_SIZE; lia]|].
  split.
  { destruct B as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9). unfold dsl_arrays.
    repeat split; (eapply cells_agree_out; [exact Hag | apply Dsub; lia | cbn; lia | lia | lia | eassumption]). }
  split; [exact C|].
  split; [eapply cells_agree_out; [exact Hag | replace (1 * PBL) with PBL by lia; exact HdP | cbn; lia | lia | lia | exact D]|].
  split; [exact E|].
  split; [eapply agree_out_trans; [exact H | eapply agree_out_weaken; [exact Hag | exact HGF]]|].
  split; [intros x Hx; apply Hgr; apply I; exact Hx|]. split; [intros x Hx; apply Hgr; apply J; exact Hx|].
  intros x Hx. apply Hgr. apply K. exact Hx.
Qed.

(* the three scalar stores memset stands for, read byte by byte *)
Definition T20 (M : word -> option byte) : word -> option byte :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5912)) (Z_to_le_bytes 8 0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5920)) (Z_to_le_bytes 8 0))
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5928)) (Z_to_le_bytes 4 0).
Lemma T20_lookup : forall M x,
  T20 M x = if (S + 5912 <=? bv_unsigned x) && (bv_unsigned x <? S + 5932) then Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) else M x.
Proof.
  intros M x. pose proof HLb as (HS & _). unfold dsl_SIZE in HS.
  assert (E8 : Z_to_le_bytes 8 0 = repeat (MemFill.ms_bb 0) 8) by reflexivity.
  assert (E4 : Z_to_le_bytes 4 0 = repeat (MemFill.ms_bb 0) 4) by reflexivity.
  unfold T20. rewrite E8, E4. rewrite !MemFill.wbytes_const_lookup by (cbn; lia).
  repeat match goal with
         | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b)
         | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
         end;
    cbn [andb]; try reflexivity; cbn [Z.of_nat Pos.of_succ_nat] in *; lia.
Qed.

(* b4, the both image: the ASan text's ib_tailA (the call of __asan_memset and the return) has no place here: the
   both code stores the scalars itself; ib_restB above goes to the return. *)

(* THE WALK: init_block from its entry to its return *)
Theorem init_block_runA : forall regs s,
  BRm mem s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ BRm m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.init_block s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' (sp - 16) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.IB_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof.
  intros regs s HB P10 P1 P2.
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & _).
  pose proof HSPH as HSPH'. unfold IB_FRAME6a, Callee6a.AM_STK, HIGHMEM_LO in HSPH'.
  destruct (ib_proA regs mem s HB (agree_out_refl _ _) HSB Hmapf P10 P1 P2)
    as (R1 & m1 & Hms1 & HB1 & Hag1 & HI1 & Hra1 & HF1).
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrSmall6u.zst_0 s TL) in HB1.
  destruct (zloopA 286 0 R1 m1 s ltac:(lia) ltac:(lia) HB1 Hag1 HI1) as (R2 & m2 & Hms2 & HB2 & Hag2 & HI2 & HS2 & HF2).
  cbn [Nat.add] in HB2.
  assert (Hra2 : rdn s6a_segs m2 (zw (sp + -8)) 8 = Some (Z_to_le_bytes 8 (bv_unsigned ra))).
  { rewrite <- Hra1. apply (rdn_agree_out s6a_segs [(S, 5968)] m1 m2); [exact HS2 | | cbn; lia | cbn; lia].
    apply disj_franges_cons; [unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in HdS; lia | apply disj_franges_nil]. }
  (* b4, the both image: no memset call; the loop's exit to the return is ib_restB *)
  destruct (ib_restB R2 m2 _ HB2 Hag2 HI2 Hra2) as (R4 & m4 & Hms4 & HB4 & Hag4 & Q2' & Q1' & HF4).
  exists R4, m4. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms4]. }
  split.
  { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TrSmall6u.init_block_eq6u. cbv zeta. eapply BR_eqst; [exact HB4|]. unfold ib_fin. cbv zeta.
    apply ib_fin_eq. }
  split; [exact Q2'|].
  split.
  { (* the stack window's shadow: init_block writes the state and its 16-byte frame only *)
    pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'.
    pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
    unfold mapped, IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk, HsubF, Hmapf, HdS.
    eapply (stk_shz0_agree s6a_segs GIF mem m4); [exact Hag4 | | exact HSTK].
    apply DeflKitA6a.nogap_apart_shadow; [| unfold Callee6a.AM_STK; lia..].
    intros x [H|[H|[]]]; unfold SHB, HIGHMEM_LO; lia. }
  (* ra comes back from the frame, sp is restored, every other register outside the clobbers is untouched *)
  reg_frame.
Qed.

End WalkIB.

(* THE CONTRACT (TreesApiF6a.init_block_run6aF) *)
Theorem init_block_run6aF_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.init_block_run6aF.
Proof.
  unfold TreesApiF6a.init_block_run6aF.
  intros RNG F mem0 mem S p PBL ds ra regs sp AMEMSET HLb HFS Hret HB HUB HSB HSS HAS HRWS HNI HCF HSPH HSP47
         HRT HMI HSTK P10 P1 P2 HRI HRF HRS HRSs HWSR.
  unfold A6A_INIT_BLOCK. replace (zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block) with ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_init_block) : word) by (apply bv_eq; reflexivity).
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & HMS0 & _ & _).
  edestruct (init_block_runA F mem0 mem S p PBL ra sp RNG) with (regs := regs) (s := ds)
    as (R & m' & Hms & HB' & _ & HST & HFR); try eassumption.
  exists R, m'. split; [exact Hms|]. split; [exact HB'|]. split; [exact HST | exact HFR].
Qed.
End FXG.
