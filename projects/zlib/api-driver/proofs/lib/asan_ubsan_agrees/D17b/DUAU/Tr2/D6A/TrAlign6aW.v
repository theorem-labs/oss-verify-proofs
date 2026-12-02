(* AU port of the 11-15 text D17b/Both/D6A/TrAlign6aW.v (md5         ): module paths and names by the port rules;
   image literals by AddrAU name (    rules    x1    x1    x1    x1    x1). Proof using pins: 8. Speed edits are proof
   only; closed types compared with the pre-speed text. *)
(* RETARGET     (                               ,                         ):    x1    x1    x1    x1    x1 : the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b4 (seat of             ): THE WALK PART of D6A/TrAlign6a.v on the both image, made by                              from the ASan walk part and from the path tool's EVENTS files. In the both image _tr_align ends in a tail jump to bi_flush (both-patched.dis l.129795; the ASan image has bi_flush inlined), so each of the four cases is one run from _tr_align's entry to bi_flush's `ret` (l.129596-      , then l.129406-      ). The dirs and reads of the runs are read from the listing by                 ; the comment below is the ASan text's. ONE PREMISE MORE than the ASan walk: HNIF (the stores lie apart from the image), because bi_flush reads the shadow base's cells again after _tr_align's stores:                          *)
(* reloc14 011f550bc583ec33818f57117e3ba149 *)
(*                    (ASan deflate kit): _tr_align on the dsl ASan image, proving TrAlignApi6a.tr_align_run6aF.
   D6U/TrAlign6u's walk, re-run on the ASan code (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Both.DUA.AddrA.f__tr_align, 1180 bytes): send_bits(STATIC_TREES << 1, 3),
   send_code(END_BLOCK, static_ltree) (code 0, length 7: the compiler folds the code) and bi_flush, all inlined, in a
   16-byte frame that saves ra; every load and store of the state and the pending buffer is behind a shadow check whose
   byte is 0 over shz0 (ShadowSym.sh_rd), as TrSmall6a. The walk runs in the footprint form (E1/SymEx2F's symexF):
   each access is placed in one of the caller's rng facts by symexF_acc_hook0 below. Four paths, by bi_valid: <= 5
   (both sends keep, bi_flush puts a byte), 6 (both keep, bi_flush puts a short), 7 - 13 (the 7 bits flush, bi_flush
   puts nothing), >= 14 (the 3 bits flush, bi_flush puts a byte). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmall6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrAlignApi6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrAlign6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.   (*                           's open-assert closers, qualified only *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section WalkTA.
Variables (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (PBL : Z) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word) (sp : Z) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p).
Local Abbreviation pend := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending ds).
Local Abbreviation bv := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid ds).
Local Abbreviation bb := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_buf ds).

Hypothesis Hret : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra.
Hypothesis HLb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BRH F S p PBL.
Hypothesis HBR0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL mem ds.
Hypothesis Hbinv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.BINV PBL ds.
Hypothesis Hroom : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_align ds) <= PBL.
Hypothesis HUB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.
Hypothesis HSB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem.
Hypothesis HSS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Hypothesis HSP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem PB PBL.
Hypothesis HAS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Hypothesis HAP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng PB PBL.
Hypothesis HPBL : 0 < PBL.
Hypothesis HCF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.call_frame F mem S PB PBL sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.FB_FRAME6a.
Hypothesis HSPH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.FB_FRAME6a <= sp.
Hypothesis HSP47 : sp <= 2 ^ 47.
Hypothesis HRI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Hypothesis HRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.FB_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.FB_FRAME6a.
Hypothesis HRS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE.
Hypothesis HRSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE)).
Hypothesis HRP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG PB PBL.
Hypothesis HRPs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of PB) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz PB PBL)).
(* b4, the both image: bi_flush reads the shadow base's two cells AGAIN after _tr_align's stores (both-patched.dis
   l.129413, l.129416 after l.129704 .. l.129792 and the tail jump l.129795): the stores must lie apart from the image.
   The wording of TrStoredApi6a.tr_stored_block_run6aF's premise.                          *)
Hypothesis HNIF : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x ->
  ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI).

Lemma taHRF' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 16) 16.
Proof using HRF. exact HRF. Qed.
Lemma taHRS' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968.
Proof using HRS. exact HRS. Qed.
Lemma taHRSd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HLb HRSs. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply shz_rng_divA; [lia | lia | exact HRSs]. Qed.
Lemma taHRPd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HLb HPBL HRPs. pose proof HLb as (_ & HPB' & _). apply shz_rng_divA; [lia | lia | exact HRPs]. Qed.

(* each access of the walk, in its object's rng fact: a shadow byte in the state's or the pending buffer's shadow, the
   frame, the pending buffer, the state, else the image (the shadow-base cells) *)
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
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H := eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p] => eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ taHRPd); [reflexivity | lia | div_lia0]
      | _ => eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ taHRSd); [reflexivity | lia | div_lia0]
      end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by taHRF'
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p] => acc_by HRP
      | context [S] => acc_by taHRS'
      | _ => acc_by HRI
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc ].

Local Ltac run fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrSmall6a.VBA in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    symexF s6a_segs bCA fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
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
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_open fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrSmall6a.VBA in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    symexF_open s6a_segs bCA fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.

(* BR across this walk's stores: TrSmall6a's br_fwdA *)
Local Ltac br_fwdA HB M :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) (Z_to_le_bytes ?w ?v) =>
      br_fwdA HB M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          lazymatch a with
          | S + 40 => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_st_pending sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5936 => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_st_bi_buf sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5940 => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_st_bi_valid sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | _ + -8 =>
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a (Z_to_le_bytes w v) H1
                            ltac:(lia) ltac:(rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia)
                            ltac:(rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in *; lia)
                            ltac:(rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia)
                            ltac:(rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; intros x Hx;
                                  match goal with Hs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges F _ 16 |- _ => apply Hs end; lia)) as H2
          | _ =>
              let Hi := fresh in
              let ty := constr:(0 <= a - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p < PBL) in
              assert (Hi : ty) by lia;
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_st_pb sg AL AD AB F mem0 S p PBL HL M1 s1 a (a - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) v H1 ltac:(lia) Hi) as H2;
              clear Hi
          end;
          clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.

Local Ltac br_finishA Hms P1 Hfr :=
  lazymatch type of Hms with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) =>
      br_fwdA HBR0 M;
      lazymatch goal with
      | HB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [rewrite <- P1; exact Hms|];
          split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_eqst; [exact HB|] | ]
      end
  end.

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

(* the model's upd4 projections and compositions: in the goal, and in the room fact H to plain arithmetic *)
Local Ltac u4red H :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TrSmallModel.upd4_bi_buf, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TrSmallModel.upd4_bi_valid, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TrSmallModel.upd4_pending_buf, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TrSmallModel.upd4_pending, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TrSmallModel.upd4_upd4;
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TrSmallModel.upd4_bi_buf, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TrSmallModel.upd4_bi_valid, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TrSmallModel.upd4_pending_buf, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TrSmallModel.upd4_pending, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.TrSmallModel.upd4_upd4 in H.
Local Ltac room H := try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.upd4 in H; cbn in H).

Definition RDA : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0)].

Theorem tr_align_runA_c1 : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp ->
  bv <= 6 -> exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_align) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_align ds)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrAlignApi6a.TA_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAP HAS HBR0 HCF HLb HNIF HPBL HRF HRI HRP HRPs HRS HRSs HSB HSP HSP47 HSPH HSS HUB Hbinv Hret Hroom.
  intros regs P10 P1 P2 CC0.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  (* the state's cells and the pending buffer apart from the image (HNIF over BRH's ranges) *)
  pose proof HLb as (_ & _ & _ & HF40 & _ & HF5940 & HFPB).
  pose proof (HNIF _ (HF40 (S + 40) ltac:(lia))) as NI40.
  pose proof (HNIF _ (HF5940 (S + 5943) ltac:(lia))) as NI5943.
  assert (NIPB : forall k, 0 <= k < PBL ->
            ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= PB + k
               < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI))
    by (intros k Hk; apply HNIF; apply HFPB; lia).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO,
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in NI40, NI5943, NIPB.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP). unfold mapped, FB_FRAME6a in Hmapf, Hk, HsubF, HdS, HdP.
  unfold FB_FRAME6a in HSPH.
  pose proof HAS as HAS'. pose proof HAP as HAP'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS', HAP', HSPH.
  assert (HSS' : shz0 s6a_segs mem S 5968) by exact HSS.
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof C40 as R40. pose proof C16 as R16. pose proof C5936 as R5936. pose proof C5940 as R5940.
  unfold cell in R40, R16, R5936, R5940. unfold dsl_SIZE in HdS.
  pose proof (sb_nb_range ds 2) as Hnb.
  pose proof Hroom as HR0. rewrite tr_align_eqA in HR0 |- *.
  (* the first send's new bi_buf, as the walk computes it *)
  assert (E : (Z.lor (szwrap 16 bb) (zaluw ALU_SLL 2 bv)) mod 2 ^ 16 = sb_nb ds 2)
    by (unfold sb_nb; apply nb_eqm2; [lia | rewrite szwrap_eqm by lia; apply Z.mod_small; lia | reflexivity]).
  destruct (Z.le_gt_cases bv 6) as [A1|A1]; [|destruct (Z.le_gt_cases bv 13) as [A2|A2]].
  - (* both sends keep: bi_buf |= 2 << bi_valid, bi_valid += 10 *)
    rewrite (send_bits_keep_eq ds) in HR0 |- * by (unfold Buf_size; lia).
    rewrite (send_bits_keep_eq (upd4 _ _ _ _ _)) in HR0 |- * by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite sb_nb_0A in HR0 |- * by (rewrite upd4_bi_buf; exact Hnb).
    u4red HR0.
    destruct (Z.eq_dec bv 6) as [B6|B6].
    + (* bi_valid 16: bi_flush puts a short *)
      rewrite bi_flush_eq16 in HR0 |- * by (rewrite upd4_bi_valid; lia).
      u4red HR0.
      room HR0.
      run_open 240%nat [false; false; false; true; false; false; false; false; true; false; false; false; false; false;
                   false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                   false; false; false]
          RDA [(10, EVar 32); (2, EVar 37)] [S; PB; pend; bb; bv; sp] NoVals.
      6: obF_acc_pre. 46: (try symexF_acc; scm). 45: (try symexF_acc; scm). 44: (try symexF_acc; scm).
      43: (try symexF_acc; scm). 42: (try symexF_acc; scm). 41: (try symexF_acc; scm). 40: (try symexF_acc; scm).
      39: (try symexF_acc; scm). 38: (try symexF_acc; scm). 37: (try symexF_acc; scm). 36: (try symexF_acc; scm).
      35: (try symexF_acc; scm). 34: (try symexF_acc; scm). 33: (try symexF_acc; scm). 32: (try symexF_acc; scm).
      31: (try symexF_acc; scm). 30: (try symexF_acc; scm). 29: (try symexF_acc; scm). 28: (try symexF_acc; scm).
      27: (try symexF_acc; scm). 26: (try symexF_acc; scm). 25: (try symexF_acc; scm). 24: (try symexF_acc; scm).
      23: (try symexF_acc; scm). 22: (try symexF_acc; scm). 21: (try symexF_acc; scm). 20: (try symexF_acc; scm).
      19: (try symexF_acc; scm). 18: (try symexF_acc; scm). 17: (try symexF_acc; scm). 16: (try symexF_acc; scm).
      15: (try symexF_acc; scm). 14: (try symexF_acc; scm). 13: (try symexF_acc; scm). 12: (try symexF_acc; scm).
      11: (try symexF_acc; scm). 10: (try symexF_acc; scm). 9: (try symexF_acc; scm). 8: (try symexF_acc; scm).
      7: (try symexF_acc; scm). 6: (try symexF_acc; scm). 5: L1SymSplitE1.l1sx_cut_sok.
      20: (L1SymSplitE1.l1sx_go; scm). 19: (L1SymSplitE1.l1sx_go; scm). 18: (L1SymSplitE1.l1sx_go; scm).
      17: (L1SymSplitE1.l1sx_go; scm). 16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm).
      14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm).
      11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm).
      8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm).
      5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_ob_fb; scm). 3: (L1SymSplitE1.l1sx_ob_vb; scm).
      2: (L1SymSplitE1.l1sx_ob_pins; scm). 1: L1SymSplitE1.l1sx_cut_sc. 66: (L1SymSplitE1.l1sx_go; scm).
      65: (L1SymSplitE1.l1sx_go; scm). 64: (L1SymSplitE1.l1sx_go; scm). 63: (L1SymSplitE1.l1sx_go; scm).
      62: (L1SymSplitE1.l1sx_go; scm). 61: (L1SymSplitE1.l1sx_go; scm). 60: (L1SymSplitE1.l1sx_go; scm).
      59: (L1SymSplitE1.l1sx_go; scm). 58: (L1SymSplitE1.l1sx_go; scm). 57: (L1SymSplitE1.l1sx_go; scm).
      56: (L1SymSplitE1.l1sx_go; scm). 55: (L1SymSplitE1.l1sx_go; scm). 54: (L1SymSplitE1.l1sx_go; scm).
      53: (L1SymSplitE1.l1sx_go; scm). 52: (L1SymSplitE1.l1sx_go; scm). 51: (L1SymSplitE1.l1sx_go; scm).
      50: (L1SymSplitE1.l1sx_go; scm). 49: (L1SymSplitE1.l1sx_go; scm). 48: (L1SymSplitE1.l1sx_go; scm).
      47: (L1SymSplitE1.l1sx_go; scm). 46: (L1SymSplitE1.l1sx_go; scm). 45: (L1SymSplitE1.l1sx_go; scm).
      44: (L1SymSplitE1.l1sx_go; scm). 43: (L1SymSplitE1.l1sx_go; scm). 42: (L1SymSplitE1.l1sx_go; scm).
      41: (L1SymSplitE1.l1sx_go; scm). 40: (L1SymSplitE1.l1sx_go; scm). 39: (L1SymSplitE1.l1sx_go; scm).
      38: (L1SymSplitE1.l1sx_go; scm). 37: (L1SymSplitE1.l1sx_go; scm). 36: (L1SymSplitE1.l1sx_go; scm).
      35: (L1SymSplitE1.l1sx_go; scm). 34: (L1SymSplitE1.l1sx_go; scm). 33: (L1SymSplitE1.l1sx_go; scm).
      32: (L1SymSplitE1.l1sx_go; scm). 31: (L1SymSplitE1.l1sx_go; scm). 30: (L1SymSplitE1.l1sx_go; scm).
      29: (L1SymSplitE1.l1sx_go; scm). 28: (L1SymSplitE1.l1sx_go; scm). 27: (L1SymSplitE1.l1sx_go; scm).
      26: (L1SymSplitE1.l1sx_go; scm). 25: (L1SymSplitE1.l1sx_go; scm). 24: (L1SymSplitE1.l1sx_go; scm).
      23: (L1SymSplitE1.l1sx_go; scm). 22: (L1SymSplitE1.l1sx_go; scm). 21: (L1SymSplitE1.l1sx_go; scm).
      20: (L1SymSplitE1.l1sx_go; scm). 19: (L1SymSplitE1.l1sx_go; scm). 18: (L1SymSplitE1.l1sx_go; scm).
      17: (L1SymSplitE1.l1sx_go; scm). 16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm).
      14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm).
      11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm).
      8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm).
      5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_go; scm). 3: (L1SymSplitE1.l1sx_go; scm).
      2: (L1SymSplitE1.l1sx_go; scm). 1: (L1SymSplitE1.l1sx_go; scm).
      symex_reg HR (2%bv : reg) as E2.
      br_finishA Hms P1 Hfr; [st_eq | reg_frame].
      all: try lia. all: try reflexivity.
      apply arr_set_congrT; [apply arr_set_congrT; [reflexivity | lia | rewrite E; symmetry; apply w8_land255_a] | lia
                            | apply byte1_eqA; exact E].
    + (* bi_valid 10 - 15: bi_flush puts a byte *)
      rewrite bi_flush_eq8 in HR0 |- * by (rewrite upd4_bi_valid; lia).
      u4red HR0.
      room HR0.
      run_open 240%nat [false; false; false; true; false; false; false; false; true; false; false; false; false; false;
                   true; false; false; false; false; false; false; false; false; false; false; false; false]
          RDA [(10, EVar 32); (2, EVar 37)] [S; PB; pend; bb; bv; sp] NoVals.
      6: obF_acc_pre. 40: (try symexF_acc; scm). 39: (try symexF_acc; scm). 38: (try symexF_acc; scm).
      37: (try symexF_acc; scm). 36: (try symexF_acc; scm). 35: (try symexF_acc; scm). 34: (try symexF_acc; scm).
      33: (try symexF_acc; scm). 32: (try symexF_acc; scm). 31: (try symexF_acc; scm). 30: (try symexF_acc; scm).
      29: (try symexF_acc; scm). 28: (try symexF_acc; scm). 27: (try symexF_acc; scm). 26: (try symexF_acc; scm).
      25: (try symexF_acc; scm). 24: (try symexF_acc; scm). 23: (try symexF_acc; scm). 22: (try symexF_acc; scm).
      21: (try symexF_acc; scm). 20: (try symexF_acc; scm). 19: (try symexF_acc; scm). 18: (try symexF_acc; scm).
      17: (try symexF_acc; scm). 16: (try symexF_acc; scm). 15: (try symexF_acc; scm). 14: (try symexF_acc; scm).
      13: (try symexF_acc; scm). 12: (try symexF_acc; scm). 11: (try symexF_acc; scm). 10: (try symexF_acc; scm).
      9: (try symexF_acc; scm). 8: (try symexF_acc; scm). 7: (try symexF_acc; scm). 6: (try symexF_acc; scm).
      5: L1SymSplitE1.l1sx_cut_sok. 18: (L1SymSplitE1.l1sx_go; scm). 17: (L1SymSplitE1.l1sx_go; scm).
      16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm). 14: (L1SymSplitE1.l1sx_go; scm).
      13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm).
      10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm).
      7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm).
      4: (L1SymSplitE1.l1sx_ob_fb; scm). 3: (L1SymSplitE1.l1sx_ob_vb; scm). 2: (L1SymSplitE1.l1sx_ob_pins; scm).
      1: L1SymSplitE1.l1sx_cut_sc. 56: (L1SymSplitE1.l1sx_go; scm). 55: (L1SymSplitE1.l1sx_go; scm).
      54: (L1SymSplitE1.l1sx_go; scm). 53: (L1SymSplitE1.l1sx_go; scm). 52: (L1SymSplitE1.l1sx_go; scm).
      51: (L1SymSplitE1.l1sx_go; scm). 50: (L1SymSplitE1.l1sx_go; scm). 49: (L1SymSplitE1.l1sx_go; scm).
      48: (L1SymSplitE1.l1sx_go; scm). 47: (L1SymSplitE1.l1sx_go; scm). 46: (L1SymSplitE1.l1sx_go; scm).
      45: (L1SymSplitE1.l1sx_go; scm). 44: (L1SymSplitE1.l1sx_go; scm). 43: (L1SymSplitE1.l1sx_go; scm).
      42: (L1SymSplitE1.l1sx_go; scm). 41: (L1SymSplitE1.l1sx_go; scm). 40: (L1SymSplitE1.l1sx_go; scm).
      39: (L1SymSplitE1.l1sx_go; scm). 38: (L1SymSplitE1.l1sx_go; scm). 37: (L1SymSplitE1.l1sx_go; scm).
      36: (L1SymSplitE1.l1sx_go; scm). 35: (L1SymSplitE1.l1sx_go; scm). 34: (L1SymSplitE1.l1sx_go; scm).
      33: (L1SymSplitE1.l1sx_go; scm). 32: (L1SymSplitE1.l1sx_go; scm). 31: (L1SymSplitE1.l1sx_go; scm).
      30: (L1SymSplitE1.l1sx_go; scm). 29: (L1SymSplitE1.l1sx_go; scm). 28: (L1SymSplitE1.l1sx_go; scm).
      27: (L1SymSplitE1.l1sx_go; scm). 26: (L1SymSplitE1.l1sx_go; scm). 25: (L1SymSplitE1.l1sx_go; scm).
      24: (L1SymSplitE1.l1sx_go; scm). 23: (L1SymSplitE1.l1sx_go; scm). 22: (L1SymSplitE1.l1sx_go; scm).
      21: (L1SymSplitE1.l1sx_go; scm). 20: (L1SymSplitE1.l1sx_go; scm). 19: (L1SymSplitE1.l1sx_go; scm).
      18: (L1SymSplitE1.l1sx_go; scm). 17: (L1SymSplitE1.l1sx_go; scm). 16: (L1SymSplitE1.l1sx_go; scm).
      15: (L1SymSplitE1.l1sx_go; scm). 14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm).
      12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm).
      9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm).
      6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_go; scm).
      3: (L1SymSplitE1.l1sx_go; scm). 2: (L1SymSplitE1.l1sx_go; scm). 1: (L1SymSplitE1.l1sx_go; scm).
      symex_reg HR (2%bv : reg) as E2.
      br_finishA Hms P1 Hfr; [st_eq | reg_frame].
      all: try lia. all: try reflexivity.
      * apply arr_set_congrT; [reflexivity | lia | rewrite E; reflexivity].
      * rewrite Z.mod_small by (pose proof (Z.mod_pos_bound (Z.lor (szwrap 16 bb) (zaluw ALU_SLL 2 bv) / 2 ^ 8) (2 ^ 8)
                                               ltac:(lia)); lia).
        rewrite div_mod_byte1A, E, Z.shiftr_div_pow2 by lia. reflexivity.
  - exfalso; keep_arith; lia.
  - exfalso; keep_arith; lia.
Qed.

Theorem tr_align_runA_c2 : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp ->
  6 < bv <= 13 -> exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_align) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_align ds)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrAlignApi6a.TA_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAP HAS HBR0 HCF HLb HNIF HPBL HRF HRI HRP HRPs HRS HRSs HSB HSP HSP47 HSPH HSS HUB Hbinv Hret Hroom.
  intros regs P10 P1 P2 CC0.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  (* the state's cells and the pending buffer apart from the image (HNIF over BRH's ranges) *)
  pose proof HLb as (_ & _ & _ & HF40 & _ & HF5940 & HFPB).
  pose proof (HNIF _ (HF40 (S + 40) ltac:(lia))) as NI40.
  pose proof (HNIF _ (HF5940 (S + 5943) ltac:(lia))) as NI5943.
  assert (NIPB : forall k, 0 <= k < PBL ->
            ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= PB + k
               < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI))
    by (intros k Hk; apply HNIF; apply HFPB; lia).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO,
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in NI40, NI5943, NIPB.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP). unfold mapped, FB_FRAME6a in Hmapf, Hk, HsubF, HdS, HdP.
  unfold FB_FRAME6a in HSPH.
  pose proof HAS as HAS'. pose proof HAP as HAP'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS', HAP', HSPH.
  assert (HSS' : shz0 s6a_segs mem S 5968) by exact HSS.
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof C40 as R40. pose proof C16 as R16. pose proof C5936 as R5936. pose proof C5940 as R5940.
  unfold cell in R40, R16, R5936, R5940. unfold dsl_SIZE in HdS.
  pose proof (sb_nb_range ds 2) as Hnb.
  pose proof Hroom as HR0. rewrite tr_align_eqA in HR0 |- *.
  (* the first send's new bi_buf, as the walk computes it *)
  assert (E : (Z.lor (szwrap 16 bb) (zaluw ALU_SLL 2 bv)) mod 2 ^ 16 = sb_nb ds 2)
    by (unfold sb_nb; apply nb_eqm2; [lia | rewrite szwrap_eqm by lia; apply Z.mod_small; lia | reflexivity]).
  destruct (Z.le_gt_cases bv 6) as [A1|A1]; [|destruct (Z.le_gt_cases bv 13) as [A2|A2]].
  - exfalso; keep_arith; lia.
  - (* the 3 bits keep, the 7 flush the new bi_buf; bi_flush puts nothing *)
    rewrite (send_bits_keep_eq ds) in HR0 |- * by (unfold Buf_size; lia).
    rewrite (send_bits_flush_eq (upd4 _ _ _ _ _)) in HR0 |- * by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite sb_nb_0A in HR0 |- * by (rewrite upd4_bi_buf; exact Hnb).
    u4red HR0.
    rewrite bi_flush_eq0 in HR0 |- * by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    u4red HR0.
    room HR0.
    pose proof (NIPB pend ltac:(lia)) as NP0. pose proof (NIPB (pend + 1) ltac:(lia)) as NP1.
    run_open 240%nat [false; false; false; true; false; false; false; false; false; false; false; false; false; false;
                 false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                 true; false; false; false; false; true; true]
        RDA [(10, EVar 32); (2, EVar 37)] [S; PB; pend; bb; bv; sp] NoVals.
    6: obF_acc_pre. 46: (try symexF_acc; scm). 45: (try symexF_acc; scm). 44: (try symexF_acc; scm).
    43: (try symexF_acc; scm). 42: (try symexF_acc; scm). 41: (try symexF_acc; scm). 40: (try symexF_acc; scm).
    39: (try symexF_acc; scm). 38: (try symexF_acc; scm). 37: (try symexF_acc; scm). 36: (try symexF_acc; scm).
    35: (try symexF_acc; scm). 34: (try symexF_acc; scm). 33: (try symexF_acc; scm). 32: (try symexF_acc; scm).
    31: (try symexF_acc; scm). 30: (try symexF_acc; scm). 29: (try symexF_acc; scm). 28: (try symexF_acc; scm).
    27: (try symexF_acc; scm). 26: (try symexF_acc; scm). 25: (try symexF_acc; scm). 24: (try symexF_acc; scm).
    23: (try symexF_acc; scm). 22: (try symexF_acc; scm). 21: (try symexF_acc; scm). 20: (try symexF_acc; scm).
    19: (try symexF_acc; scm). 18: (try symexF_acc; scm). 17: (try symexF_acc; scm). 16: (try symexF_acc; scm).
    15: (try symexF_acc; scm). 14: (try symexF_acc; scm). 13: (try symexF_acc; scm). 12: (try symexF_acc; scm).
    11: (try symexF_acc; scm). 10: (try symexF_acc; scm). 9: (try symexF_acc; scm). 8: (try symexF_acc; scm).
    7: (try symexF_acc; scm). 6: (try symexF_acc; scm). 5: L1SymSplitE1.l1sx_cut_sok.
    20: (L1SymSplitE1.l1sx_go; scm). 19: (L1SymSplitE1.l1sx_go; scm). 18: (L1SymSplitE1.l1sx_go; scm).
    17: (L1SymSplitE1.l1sx_go; scm). 16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm).
    14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm).
    11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm).
    8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm).
    5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_ob_fb; scm). 3: (L1SymSplitE1.l1sx_ob_vb; scm).
    2: (L1SymSplitE1.l1sx_ob_pins; scm). 1: L1SymSplitE1.l1sx_cut_sc. 71: (L1SymSplitE1.l1sx_go; scm).
    70: (L1SymSplitE1.l1sx_go; scm). 69: (L1SymSplitE1.l1sx_go; scm). 68: (L1SymSplitE1.l1sx_go; scm).
    67: (L1SymSplitE1.l1sx_go; scm). 66: (L1SymSplitE1.l1sx_go; scm). 65: (L1SymSplitE1.l1sx_go; scm).
    64: (L1SymSplitE1.l1sx_go; scm). 63: (L1SymSplitE1.l1sx_go; scm). 62: (L1SymSplitE1.l1sx_go; scm).
    61: (L1SymSplitE1.l1sx_go; scm). 60: (L1SymSplitE1.l1sx_go; scm). 59: (L1SymSplitE1.l1sx_go; scm).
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
    symex_reg HR (2%bv : reg) as E2.
    br_finishA Hms P1 Hfr; [st_eq | reg_frame].
    all: try lia. all: try reflexivity.
    + apply arr_set_congrT; [apply arr_set_congrT; [reflexivity | lia | rewrite E; symmetry; apply w8_land255_a] | lia
                          | apply byte1_eqA; exact E].
    + rewrite Z.mod_0_l by lia. change (wrap16 0) with 0. rewrite Z.shiftr_0_l. reflexivity.
    + rewrite szwrap32_small by lia. unfold Buf_size. lia.
  - exfalso; keep_arith; lia.
Qed.

Theorem tr_align_runA_c3 : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp ->
  13 < bv -> exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_align) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_align ds)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrAlignApi6a.TA_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAP HAS HBR0 HCF HLb HNIF HPBL HRF HRI HRP HRPs HRS HRSs HSB HSP HSP47 HSPH HSS HUB Hbinv Hret Hroom.
  intros regs P10 P1 P2 CC0.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  (* the state's cells and the pending buffer apart from the image (HNIF over BRH's ranges) *)
  pose proof HLb as (_ & _ & _ & HF40 & _ & HF5940 & HFPB).
  pose proof (HNIF _ (HF40 (S + 40) ltac:(lia))) as NI40.
  pose proof (HNIF _ (HF5940 (S + 5943) ltac:(lia))) as NI5943.
  assert (NIPB : forall k, 0 <= k < PBL ->
            ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= PB + k
               < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI))
    by (intros k Hk; apply HNIF; apply HFPB; lia).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO,
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI in NI40, NI5943, NIPB.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP). unfold mapped, FB_FRAME6a in Hmapf, Hk, HsubF, HdS, HdP.
  unfold FB_FRAME6a in HSPH.
  pose proof HAS as HAS'. pose proof HAP as HAP'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS', HAP', HSPH.
  assert (HSS' : shz0 s6a_segs mem S 5968) by exact HSS.
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof C40 as R40. pose proof C16 as R16. pose proof C5936 as R5936. pose proof C5940 as R5940.
  unfold cell in R40, R16, R5936, R5940. unfold dsl_SIZE in HdS.
  pose proof (sb_nb_range ds 2) as Hnb.
  pose proof Hroom as HR0. rewrite tr_align_eqA in HR0 |- *.
  (* the first send's new bi_buf, as the walk computes it *)
  assert (E : (Z.lor (szwrap 16 bb) (zaluw ALU_SLL 2 bv)) mod 2 ^ 16 = sb_nb ds 2)
    by (unfold sb_nb; apply nb_eqm2; [lia | rewrite szwrap_eqm by lia; apply Z.mod_small; lia | reflexivity]).
  destruct (Z.le_gt_cases bv 6) as [A1|A1]; [|destruct (Z.le_gt_cases bv 13) as [A2|A2]].
  - exfalso; keep_arith; lia.
  - exfalso; keep_arith; lia.
  - (* the 3 bits flush, the 7 keep; bi_flush puts a byte *)
    rewrite (send_bits_flush_eq ds) in HR0 |- * by (unfold Buf_size; lia).
    rewrite (send_bits_keep_eq (upd4 _ _ _ _ _)) in HR0 |- * by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite sb_nb_0A in HR0 |- * by (rewrite upd4_bi_buf, srl2_valA by lia; lia).
    u4red HR0.
    rewrite bi_flush_eq8 in HR0 |- * by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    u4red HR0.
    room HR0.
    pose proof (NIPB pend ltac:(lia)) as NP0. pose proof (NIPB (pend + 1) ltac:(lia)) as NP1.
    run_open 240%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                 false; false; false; false; false; false; false; false; false; true; false; false; true; false;
                 false; false; false; false; true; false; false; false; false; false; false; false; false; false;
                 false; false; false]
        RDA [(10, EVar 32); (2, EVar 37)] [S; PB; pend; bb; bv; sp] NoVals.
    6: obF_acc_pre. 60: (try symexF_acc; scm). 59: (try symexF_acc; scm). 58: (try symexF_acc; scm).
    57: (try symexF_acc; scm). 56: (try symexF_acc; scm). 55: (try symexF_acc; scm). 54: (try symexF_acc; scm).
    53: (try symexF_acc; scm). 52: (try symexF_acc; scm). 51: (try symexF_acc; scm). 50: (try symexF_acc; scm).
    49: (try symexF_acc; scm). 48: (try symexF_acc; scm). 47: (try symexF_acc; scm). 46: (try symexF_acc; scm).
    45: (try symexF_acc; scm). 44: (try symexF_acc; scm). 43: (try symexF_acc; scm). 42: (try symexF_acc; scm).
    41: (try symexF_acc; scm). 40: (try symexF_acc; scm). 39: (try symexF_acc; scm). 38: (try symexF_acc; scm).
    37: (try symexF_acc; scm). 36: (try symexF_acc; scm). 35: (try symexF_acc; scm). 34: (try symexF_acc; scm).
    33: (try symexF_acc; scm). 32: (try symexF_acc; scm). 31: (try symexF_acc; scm). 30: (try symexF_acc; scm).
    29: (try symexF_acc; scm). 28: (try symexF_acc; scm). 27: (try symexF_acc; scm). 26: (try symexF_acc; scm).
    25: (try symexF_acc; scm). 24: (try symexF_acc; scm). 23: (try symexF_acc; scm). 22: (try symexF_acc; scm).
    21: (try symexF_acc; scm). 20: (try symexF_acc; scm). 19: (try symexF_acc; scm). 18: (try symexF_acc; scm).
    17: (try symexF_acc; scm). 16: (try symexF_acc; scm). 15: (try symexF_acc; scm). 14: (try symexF_acc; scm).
    13: (try symexF_acc; scm). 12: (try symexF_acc; scm). 11: (try symexF_acc; scm). 10: (try symexF_acc; scm).
    9: (try symexF_acc; scm). 8: (try symexF_acc; scm). 7: (try symexF_acc; scm). 6: (try symexF_acc; scm).
    5: L1SymSplitE1.l1sx_cut_sok. 22: (L1SymSplitE1.l1sx_go; scm). 21: (L1SymSplitE1.l1sx_go; scm).
    20: (L1SymSplitE1.l1sx_go; scm). 19: (L1SymSplitE1.l1sx_go; scm). 18: (L1SymSplitE1.l1sx_go; scm).
    17: (L1SymSplitE1.l1sx_go; scm). 16: (L1SymSplitE1.l1sx_go; scm). 15: (L1SymSplitE1.l1sx_go; scm).
    14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm). 12: (L1SymSplitE1.l1sx_go; scm).
    11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm). 9: (L1SymSplitE1.l1sx_go; scm).
    8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm). 6: (L1SymSplitE1.l1sx_go; scm).
    5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_ob_fb; scm). 3: (L1SymSplitE1.l1sx_ob_vb; scm).
    2: (L1SymSplitE1.l1sx_ob_pins; scm). 1: L1SymSplitE1.l1sx_cut_sc. 85: (L1SymSplitE1.l1sx_go; scm).
    84: (L1SymSplitE1.l1sx_go; scm). 83: (L1SymSplitE1.l1sx_go; scm). 82: (L1SymSplitE1.l1sx_go; scm).
    81: (L1SymSplitE1.l1sx_go; scm). 80: (L1SymSplitE1.l1sx_go; scm). 79: (L1SymSplitE1.l1sx_go; scm).
    78: (L1SymSplitE1.l1sx_go; scm). 77: (L1SymSplitE1.l1sx_go; scm). 76: (L1SymSplitE1.l1sx_go; scm).
    75: (L1SymSplitE1.l1sx_go; scm). 74: (L1SymSplitE1.l1sx_go; scm). 73: (L1SymSplitE1.l1sx_go; scm).
    72: (L1SymSplitE1.l1sx_go; scm). 71: (L1SymSplitE1.l1sx_go; scm). 70: (L1SymSplitE1.l1sx_go; scm).
    69: (L1SymSplitE1.l1sx_go; scm). 68: (L1SymSplitE1.l1sx_go; scm). 67: (L1SymSplitE1.l1sx_go; scm).
    66: (L1SymSplitE1.l1sx_go; scm). 65: (L1SymSplitE1.l1sx_go; scm). 64: (L1SymSplitE1.l1sx_go; scm).
    63: (L1SymSplitE1.l1sx_go; scm). 62: (L1SymSplitE1.l1sx_go; scm). 61: (L1SymSplitE1.l1sx_go; scm).
    60: (L1SymSplitE1.l1sx_go; scm). 59: (L1SymSplitE1.l1sx_go; scm). 58: (L1SymSplitE1.l1sx_go; scm).
    57: (L1SymSplitE1.l1sx_go; scm). 56: (L1SymSplitE1.l1sx_go; scm). 55: (L1SymSplitE1.l1sx_go; scm).
    54: (L1SymSplitE1.l1sx_go; scm). 53: (L1SymSplitE1.l1sx_go; scm). 52: (L1SymSplitE1.l1sx_go; scm).
    51: (L1SymSplitE1.l1sx_go; scm). 50: (L1SymSplitE1.l1sx_go; scm). 49: (L1SymSplitE1.l1sx_go; scm).
    48: (L1SymSplitE1.l1sx_go; scm). 47: (L1SymSplitE1.l1sx_go; scm). 46: (L1SymSplitE1.l1sx_go; scm).
    45: (L1SymSplitE1.l1sx_go; scm). 44: (L1SymSplitE1.l1sx_go; scm). 43: (L1SymSplitE1.l1sx_go; scm).
    42: (L1SymSplitE1.l1sx_go; scm). 41: (L1SymSplitE1.l1sx_go; scm). 40: (L1SymSplitE1.l1sx_go; scm).
    39: (L1SymSplitE1.l1sx_go; scm). 38: (L1SymSplitE1.l1sx_go; scm). 37: (L1SymSplitE1.l1sx_go; scm).
    36: (L1SymSplitE1.l1sx_go; scm). 35: (L1SymSplitE1.l1sx_go; scm). 34: (L1SymSplitE1.l1sx_go; scm).
    33: (L1SymSplitE1.l1sx_go; scm). 32: (L1SymSplitE1.l1sx_go; scm). 31: (L1SymSplitE1.l1sx_go; scm).
    30: (L1SymSplitE1.l1sx_go; scm). 29: (L1SymSplitE1.l1sx_go; scm). 28: (L1SymSplitE1.l1sx_go; scm).
    27: (L1SymSplitE1.l1sx_go; scm). 26: (L1SymSplitE1.l1sx_go; scm). 25: (L1SymSplitE1.l1sx_go; scm).
    24: (L1SymSplitE1.l1sx_go; scm). 23: (L1SymSplitE1.l1sx_go; scm). 22: (L1SymSplitE1.l1sx_go; scm).
    21: (L1SymSplitE1.l1sx_go; scm). 20: (L1SymSplitE1.l1sx_go; scm). 19: (L1SymSplitE1.l1sx_go; scm).
    18: (L1SymSplitE1.l1sx_go; scm). 17: (L1SymSplitE1.l1sx_go; scm). 16: (L1SymSplitE1.l1sx_go; scm).
    15: (L1SymSplitE1.l1sx_go; scm). 14: (L1SymSplitE1.l1sx_go; scm). 13: (L1SymSplitE1.l1sx_go; scm).
    12: (L1SymSplitE1.l1sx_go; scm). 11: (L1SymSplitE1.l1sx_go; scm). 10: (L1SymSplitE1.l1sx_go; scm).
    9: (L1SymSplitE1.l1sx_go; scm). 8: (L1SymSplitE1.l1sx_go; scm). 7: (L1SymSplitE1.l1sx_go; scm).
    6: (L1SymSplitE1.l1sx_go; scm). 5: (L1SymSplitE1.l1sx_go; scm). 4: (L1SymSplitE1.l1sx_go; scm).
    3: (L1SymSplitE1.l1sx_go; scm). 2: (L1SymSplitE1.l1sx_go; scm). 1: (L1SymSplitE1.l1sx_go; scm).
    symex_reg HR (2%bv : reg) as E2.
    br_finishA Hms P1 Hfr; [st_eq | reg_frame].
    all: try lia. all: try reflexivity.
    + apply arr_set_congrT; [apply arr_set_congrT; [apply arr_set_congrT; [reflexivity | lia | exact (byte0_eq _ _ E)]
                                                   | lia | apply byte1_eqA; exact E] | lia |].
      rewrite srl2_eqA by lia. reflexivity.
    + assert (B : bv = 14 \/ bv = 15 \/ bv = 16) by lia.
      destruct B as [B|[B|B]]; rewrite B; reflexivity.
    + rewrite szwrap32_small by lia. unfold Buf_size. lia.
Qed.

Theorem tr_align_runA : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_align) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_align ds)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrAlignApi6a.TA_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAP HAS HBR0 HCF HLb HNIF HPBL HRF HRI HRP HRPs HRS HRSs HSB HSP HSP47 HSPH HSS HUB Hbinv Hret Hroom.
  intros regs P10 P1 P2.
  destruct (Z.le_gt_cases bv 6) as [C1|C1]; [exact (tr_align_runA_c1 regs P10 P1 P2 C1) | destruct (Z.le_gt_cases bv 13) as [C2|C2]; [exact (tr_align_runA_c2 regs P10 P1 P2 (conj C1 C2)) | exact (tr_align_runA_c3 regs P10 P1 P2 C2)]].
Qed.

End WalkTA.

Theorem tr_align_run6aF_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrAlignApi6a.tr_align_run6aF.
Proof.
  unfold tr_align_run6aF, A6A_TR_ALIGN. intros.
  replace (zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_align) with ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_align) : word) by (apply bv_eq; reflexivity).
  eapply tr_align_runA; eassumption.
Qed.

End FXG.
