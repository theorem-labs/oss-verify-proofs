(*             (            ;     speed edition, SUPERSEDES         ): proof only, every sentence under the     gate
   (       tsbbp3 - tsbbp6, same-load variant rounds tsbbv1 - tsbbv3b): each inline symexF run in the     OPEN-ASSERT
   split (symexF_open and ob_sc .. ob_acc word for word from the placed DStA6a_B), mcA's scs obligation in goal ranges;
   the shadow accesses and shadow-byte bounds by the new helper lemmas sh_acc_divB (TrStored6a edition 3's sh_acc_divA,
   a local copy) and sh_bndB, div_lia0 / the old closers kept as the fallback; mcA's AMEMCPY destruct as one
   `specialize` per argument (word for word, in order); FRMA's four cells one sentence each *)
(*             (            ,    ): the 11-15 image bound of `rng RNG` in the approved span form `rng RNG AddrA.img_lo
   (AddrA.img_hi - AddrA.img_lo)`; the call's 11-15 return-address literal written _tr_stored_block + 0x378 by name
   (the function is byte-equal to 11-15, BYTECMP) *)
(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 338cd4e86944b51d7dcc20b61a025ace *)
(*                    (ASan deflate kit): _tr_stored_block on the dsl ASan image, the end and the theorem: from the len
   test (f + 0x320, TrStored6a.hdA's end) either straight to the join (len = 0) or through __asan_memcpy of the block
   (len <> 0, CalleeFk6a.asan_memcpy_run6aFk), then pending += len and the epilogue; tr_stored_block_run6aF, in the
   footprint form as TrStored6a. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrStoredApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TrStored6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*              #[local], GLOBAL REDEFINITIONS class A *)
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** mem_inv across a change of bytes that were there *)
Lemma mem_inv_agreeA : forall (Fc : franges) (m m' : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs m -> agree_out Fc m m' ->
  (forall x : word, in_franges Fc (bv_unsigned x) -> m x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs m'.
Proof.
  intros Fc m m' Hinv Hag Hm a b Ha.
  destruct (m a) eqn:E.
  - exact (Hinv a b0 E).
  - exfalso. assert (Hn : ~ in_franges Fc (bv_unsigned a)) by (intro H; exact (Hm a H E)).
    rewrite (Hag a Hn), E in Ha. discriminate.
Qed.

Section WalkSB2.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation W := (p_window p).
Local Abbreviation WL := (arr_len (ds_window ds)).
Local Abbreviation pend := (ds_pending ds).
Local Abbreviation bv := (ds_bi_valid ds).
Local Abbreviation bb := (ds_bi_buf ds).
Local Abbreviation P2 := (tsb_hP ds + 1 + 1 + 1 + 1).

Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis Hret : ret_ok ra.
Hypothesis HLb : BRH F S p PBL.
Hypothesis Hbu : sub_franges F (S + 5944) 4.  (* zlib 1.4: bi_used (TrStored6a.Hbu) *)
Hypothesis HBR0 : BR6a F mem0 S p PBL mem ds.
Hypothesis Hbinv : BINV PBL ds.
Hypothesis Hroom : ds_pending (tr_stored_block ds buf len last) <= PBL.
Hypothesis Hlast : 0 <= last <= 1.
Hypothesis Hlen : 0 <= len < 2 ^ 32.
Hypothesis HPBL : 0 < PBL.
Hypothesis HCF : call_frame F mem S PB PBL sp (SB_FRAME6a + AM_STK).
Hypothesis HNI : forall x, in_franges F x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Hypothesis Hsrc : tsb_src6a F mem p ds buf bufp len.
Hypothesis HUB : UBT S p.
Hypothesis HRT : rt_cellsA mem.
Hypothesis HMI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs mem.
Hypothesis HSS : shz0 s6a_segs mem S dsl_SIZE.
Hypothesis HSP : shz0 s6a_segs mem PB PBL.
Hypothesis HAS : amem_rng S dsl_SIZE.
Hypothesis HAP : amem_rng PB PBL.
Hypothesis HWP : rwin mem PB PBL.
Hypothesis HSK : stk_shz0 s6a_segs mem (sp - SB_FRAME6a) AM_STK.
Hypothesis HHI : HIGHMEM_LO <= sp - SB_FRAME6a - AM_STK.
Hypothesis HSP47 : sp <= 2 ^ 47.
Hypothesis HRI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Hypothesis HRF : rng RNG (sp - SB_FRAME6a - AM_STK) (SB_FRAME6a + AM_STK).
Hypothesis HRS : rng RNG S dsl_SIZE.
Hypothesis HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)).
Hypothesis HRP : rng RNG PB PBL.
Hypothesis HRPs : win_shad_rng RNG PB PBL.
Hypothesis HRB : len <> 0 -> rng RNG bufp len /\ win_shad_rng RNG bufp len.

Local Abbreviation sb_s2 := (TrStored6a.sb_s2 ds len last).
Local Abbreviation FRMA := (TrStored6a.FRMA ra sp).
Local Abbreviation Fhd := (TrStored6a.Fhd S p PBL sp).
Local Abbreviation hdA := (TrStored6a.hdA F mem0 mem S p PBL ds ra sp buf bufp len last RNG HLb Hbu HBR0 Hbinv Hroom Hlast
                            Hlen HPBL HCF HUB HRT HSS HSP HAS HAP HHI HSP47 HRI HRF HRS HRSs HRP HRPs).
Local Abbreviation HR1A := (TrStored6a.HR1A PBL ds buf len last Hbinv Hroom).

(* the footprint facts as the walk's accesses meet them (TrStored6a's) *)
Lemma HRF' : rng RNG (sp - 4128) 4128.
Proof. replace (sp - 4128) with (sp - SB_FRAME6a - AM_STK) by (unfold SB_FRAME6a, AM_STK; lia). exact HRF. Qed.
Lemma HRS' : rng RNG S 5968.
Proof. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply TrStored6a.shz_rng_div; [lia | lia | exact HRSs]. Qed.

(*             (    speed,        tsbbp3 / tsbbp4): a shadow access inside a shadow rng, and a shadow byte's address
   bounds, without Z.div_mod_to_equations in the walk's context (sh_acc_divB = TrStored6a edition 3's sh_acc_divA) *)
Lemma sh_acc_divB : forall P n X c, P <= X <= P + n - 1 ->
  P / 2 ^ 3 + c <= X / 2 ^ 3 + c /\
  X / 2 ^ 3 + c + Z.of_nat 1 <= P / 2 ^ 3 + c + ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
Proof.
  intros P n X c H.
  assert (A : P / 2 ^ 3 <= X / 2 ^ 3) by (apply Z.div_le_mono; lia).
  assert (B : X / 2 ^ 3 <= (P + n - 1) / 2 ^ 3) by (apply Z.div_le_mono; lia).
  first [ lia | (Z.div_mod_to_equations; lia) ].
Qed.
Lemma sh_bndB : forall x, 0 <= x < 2 ^ 64 -> 0 <= x / 2 ^ 3 + 2147450880 /\ x / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof. intros x H. Z.div_mod_to_equations; lia. Qed.

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
(*             (    speed): a shadow access by sh_acc_divB (div_lia0 the fallback) *)
Local Ltac sh_acc_byB :=
  first [ solve [rewrite ?(Z.mod_small _ (2 ^ 64)) by lia; apply sh_acc_divB; lia] | div_lia0 ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
(* the end's accesses: the state's fields and their shadow bytes, the frame *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) => eapply (rng_acc_litZ _ _ _ _ _ _ HRSd); [reflexivity | lia | sh_acc_byB]
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
      | context [p_pending_buf p] => acc_by HRP
      | context [S] => acc_by HRS'
      | _ => acc_by HRI
      end
  end.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac reg_goal HR Hfr :=
  first [ lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end; assumption
        | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
          rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia | assumption | apply zw_u] ].

(* the head's facts about what it writes: in F, in the band, outside the image *)
Lemma Fhd_facts :
  (forall x, in_franges Fhd x -> in_franges F x)
  /\ (forall x, in_franges Fhd x -> x < SHB \/ HIGHMEM_LO <= x)
  /\ (forall x, in_franges Fhd x -> ~ (IMG6A_LO <= x < IMG6A_HI)).
Proof.
  pose proof HLb as (HS' & HPB' & HD' & H40 & H36 & H44 & HP). unfold dsl_SIZE in HS', HD'.
  pose proof HCF as (Hk & HsubF & _ & _ & _). unfold SB_FRAME6a, AM_STK in Hk, HsubF.
  assert (HF : forall x, in_franges Fhd x -> in_franges F x).
  { unfold TrStored6a.Fhd. intros x [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]; cbn in Hx.
    - apply H40. lia. - apply H36. lia. - apply H44. lia. - apply HP. exact Hx. - apply HsubF. lia.
    - apply Hbu. lia. }
  split; [exact HF|]. split; [|intros x Hx; exact (HNI x (HF x Hx))].
  pose proof HAS as HAS'. pose proof HAP as HAP'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in *. unfold SB_FRAME6a, AM_STK in HHI.
  unfold TrStored6a.Fhd. intros x [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]; cbn in Hx; lia.
Qed.

(* the ASan facts across the head's writes *)
Lemma mid_factsA : forall M, agree_out Fhd mem M -> (forall x, mem x <> None -> M x <> None) ->
  rt_cellsA M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M
  /\ shz0 s6a_segs M S dsl_SIZE /\ shz0 s6a_segs M PB PBL /\ rwin M PB PBL
  /\ stk_shz0 s6a_segs M (sp - SB_FRAME6a) AM_STK.
Proof.
  intros M Hag Hgr. pose proof Fhd_facts as (HF & NG & NI).
  pose proof HAS as HAS'. pose proof HAP as HAP'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS', HAP'.
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP). unfold mapped, SB_FRAME6a, AM_STK in Hk, HsubF, Hmapf, HdS, HdP.
  unfold SB_FRAME6a, AM_STK, HIGHMEM_LO in HHI.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  split; [exact (rt_cellsA_agree Fhd mem M HRT Hag NI)|].
  split.
  { apply (mem_inv_agreeA Fhd mem M HMI Hag). unfold TrStored6a.Fhd.
    intros x [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]; cbn in Hx; first [apply MS; lia | apply MP; lia | apply Hmapf; lia]. }
  split; [eapply shz0_agree; [exact Hag | | exact HSS]; apply nogap_apart_shadow; [exact NG | | | ]; unfold dsl_SIZE; lia|].
  split; [eapply shz0_agree; [exact Hag | | exact HSP]; apply nogap_apart_shadow; [exact NG | | | ]; lia|].
  split; [exact (rwin_agree Fhd mem M _ _ HWP Hag NG)|].
  unfold SB_FRAME6a, AM_STK. eapply stk_shz0_agree; [exact Hag | | exact HSK].
  apply nogap_apart_shadow; [exact NG | | | ]; lia.
Qed.

Definition tCA : cfg :=
  CFG [] [] [EVar 36%nat] [AddrA.f___asan_memcpy; (addr! (AddrA.f__tr_stored_block + 0x378))] [].

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_store_auto
            | repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end; Z.div_mod_to_equations; lia
            | symexF_acc ].
(*             (    speed, ENGINE rows: the OPEN-ASSERT split of                      ): symexF_open and ob_sc .. ob_acc
   word for word from the placed                             (             's r2 port of E1.SymEx2F's symexF) *)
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
Local Ltac ob_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_rg :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
(*             (    speed): ob_acc / ob_rg cut after their symex_cbn (which makes the goals) *)
Local Ltac acc_open := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac rg_open :=
  cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn.
Local Ltac sc_open := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac rg_rest :=
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.


(** len = 0: from the len test straight to the join *)
Lemma mid0A : forall regs M, len = 0 -> getr regs 8 = zw len ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_stored_block + 0x350)) : word) M s6a_rom)
              (mkst R ((waddr! (AddrA.f__tr_stored_block + 0x378)) : word) M s6a_rom)
    /\ (forall r : reg, reg_in r [] = false -> getr R r = getr regs r).
Proof.
  intros regs M L0 P8. rewrite L0 in P8.
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs tCA 4%nat [true] NoReads [(8, ELit 0)] (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0' RNG
      (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
  6: (ob_acc; try solve [side_closer]). 5: (rg_open; first [ solve [apply sh_bndB; lia] | (rg_rest; try solve [side_closer]) ]). 4: (ob_fb; try solve [side_closer]).
  3: (ob_vb; try solve [side_closer]). 2: (ob_pins; try solve [side_closer]). 1: (ob_sc; try solve [side_closer]).
  all: try solve [side_closer].
  lazymatch goal with Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms | exact Hfr]
  end.
Qed.

(* the state after the block's bytes *)
Definition sb_s3 (off : Z) : deflate_state :=
  set_pending_buf sb_s2 (arr_blit (ds_pending_buf sb_s2) P2 (ds_window sb_s2) off len).

(* the registers the copy may change: the call's ra, and __asan_memcpy's temporaries *)
Definition mc_clob : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Lemma ret_ok_zwB : forall z, 0 <= z < 2 ^ 64 -> z mod 2 = 0 -> ret_ok (zw z).
Proof. intros z Hz H2. apply ret_ok_even. rewrite u_zw_small by lia. exact H2. Qed.

(** len <> 0: the memcpy call's set-up, then __asan_memcpy of the block into the pending buffer; to the join *)
Lemma mcA : forall regs regs0 M off,
  BR6a F mem0 S p PBL M sb_s2 -> FRMA regs0 M -> agree_out Fhd mem M -> (forall x, mem x <> None -> M x <> None) ->
  getr regs 2 = zw (sp + -32) -> getr regs 8 = zw len -> getr regs 9 = zw (S + 40) ->
  getr regs 18 = zw ((S + 40) / 2 ^ 3 + 2147450880) -> getr regs 10 = zw (S + 16) ->
  getr regs 13 = zw ((S + 16) / 2 ^ 3 + 2147450880) -> getr regs 11 = zw bufp ->
  len <> 0 -> buf = Some off ->
  exists R M', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_stored_block + 0x350)) : word) M s6a_rom)
                 (mkst R ((waddr! (AddrA.f__tr_stored_block + 0x378)) : word) M' s6a_rom)
    /\ BR6a F mem0 S p PBL M' (sb_s3 off) /\ FRMA regs0 M'
    /\ stk_shz0 s6a_segs M' (sp - SB_FRAME6a) AM_STK /\ shz0 s6a_segs M' S dsl_SIZE
    /\ getr R 2 = zw (sp + -32) /\ getr R 8 = zw len /\ getr R 9 = zw (S + 40)
    /\ getr R 18 = zw ((S + 40) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, reg_in r mc_clob = false -> getr R r = getr regs r).
Proof.
  intros regs regs0 M off HB2 HF2 Hag2 Hgr2 P2r P8 P9 P18 P10 P13 P11 Hl0 Hbuf.
  destruct (mid_factsA M Hag2 Hgr2) as (RTC & HMI2 & HSS2 & HSP2 & HWP2 & HSK2).
  pose proof Fhd_facts as (HF & NG & NI).
  destruct (Hsrc Hl0) as (off' & Hbuf' & Hbufp & Hoff0 & Hoff1 & HWc & HWb & HW0 & HW1 & HWF & HSW & HWW).
  rewrite Hbuf in Hbuf'. injection Hbuf' as <-.
  pose proof HLb as (HS' & HPB' & HD' & H40 & H36 & H44 & HFPB). unfold dsl_SIZE in HS', HD'.
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP).
  unfold mapped, SB_FRAME6a, AM_STK, dsl_SIZE in Hk, HsubF, Hmapf, HdS, HdP.
  pose proof HHI as HHI'. unfold SB_FRAME6a, AM_STK, HIGHMEM_LO in HHI'.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB2) as (_ & _ & _ & _ & _ & MS2 & MP2 & _). unfold mapped, dsl_SIZE in MS2, MP2.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB2) as (C40 & C16 & _ & _ & _).
  unfold cell in C40, C16. cbn [TrStored6a.sb_s2 upd4 ds_pending set_bi_valid set_bi_buf set_pending set_pending_buf] in C40.
  pose proof HR1A as HRm. pose proof (tsb_hP_range ds) as HPr.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  open_ubt HUB.
  pose proof HAS as HAS'. pose proof HAP as HAP'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS', HAP'.
  assert (HSS2' : shz0 s6a_segs M S 5968) by exact HSS2.
  (* the window, unchanged by the head (it is apart from F) *)
  assert (HWdisj : disj_franges Fhd W WL).
  { intros x Hx Hin. exact (HWF x Hx (HF x Hin)). }
  assert (HWc2 : cells s6a_segs M W 1 1 WL (arr_get (ds_window ds))).
  { apply (cells_agree_out s6a_segs Fhd mem M); try lia; [exact Hag2 | replace (1 * WL) with WL by lia; exact HWdisj | exact HWc]. }
  assert (HSW2 : shz0 s6a_segs M W WL).
  { pose proof HWW as (AW & _). unfold amem_rng, SHB, HIGHMEM_LO in AW.
    eapply shz0_agree; [exact Hag2 | | exact HSW]. apply nogap_apart_shadow; [exact NG | | | ]; lia. }
  pose proof (rwin_agree Fhd mem M _ _ HWW Hag2 NG) as HWW2.
  pose proof HWW2 as (AW2 & _). unfold amem_rng, SHB, HIGHMEM_LO in AW2.
  assert (HapPW : PB + PBL <= W \/ W + WL <= PB) by (apply (franges_apart F); [exact HFPB | exact HWF | lia | lia]).
  assert (HapFW : sp - 4128 + 4128 <= W \/ W + WL <= sp - 4128)
    by (apply (franges_apart F); [exact HsubF | exact HWF | lia | lia]).
  set (n := Z.to_nat len).
  set (bs := fbytes (arr_get (ds_window ds)) off n).
  assert (Hn : Z.of_nat n = len) by (subst n; apply Z2Nat.id; lia).
  assert (Hrd : rdn s6a_segs M (zw (W + off)) n = Some bs).
  { subst bs. apply (cells_rdn s6a_segs M W WL); try lia. exact HWc2. }
  assert (Hbsl : length bs = n) by (subst bs; apply fbytes_length).
  (* the set-up: a0 = pending_buf + pending, a2 = len, call *)
  pose proof (u64_range (getr regs 11)) as U11.
  assert (P11' : getr regs 11 = zw (bv_unsigned (getr regs 11))) by (symmetry; apply zw_u).
  destruct (HRB Hl0) as (HRW & HRWs). rewrite Hbufp in HRW, HRWs.
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs tCA 12%nat [false; false; false]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 33); RVal (EVar 34)]
      [(2, EAdd (EVar 36) (ELit (-32))); (8, EVar 35); (9, EAdd (EVar 32) (ELit 40)); (10, EAdd (EVar 32) (ELit 16));
       (11, EVar 37); (13, EAdd (EShr (EAdd (EVar 32) (ELit 16)) 3) (ELit 2147450880));
       (18, EAdd (EShr (EAdd (EVar 32) (ELit 40)) 3) (ELit 2147450880))]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 32); (36%nat, 2 ^ 63); (37%nat, 2 ^ 64)]
      NoRegions [S; PB; P2; len; sp; bv_unsigned (getr regs 11)] NoVals F0 F0' RNG
      (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
  6: (ob_acc; try solve [side_closer]). 5: (rg_open; first [ solve [apply sh_bndB; lia] | (rg_rest; try solve [side_closer]) ]). 4: (ob_fb; try solve [side_closer]).
  3: (ob_vb; try solve [side_closer]). 2: (ob_pins; try solve [side_closer]). 1: sc_open. 3-7: (symex_auto; try solve [side_closer]). 1-2: (symex_auto; try solve [side_closer]).
  all: try solve [side_closer].
  (* the call: __asan_memcpy(pending_buf + P2, bufp, len), returning to the join *)
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (2%bv : reg) as A2. symex_reg HR (10%bv : reg) as A10.
  symex_reg HR (12%bv : reg) as A12.
  assert (A11 : getr R 11 = zw (W + off)) by (rewrite (Hfr 11%bv eq_refl), P11, Hbufp; reflexivity).
  clear HR Hinv.
  assert (HSKc : stk_shz0 s6a_segs M (sp + -32) AM_STK)
    by (replace (sp + -32) with (sp - SB_FRAME6a) by (unfold SB_FRAME6a; lia); exact HSK2).
  assert (A12' : getr R 12 = zw (Z.of_nat n)) by (rewrite Hn; exact A12).
  pose proof (AMEMCPY RNG M R (PB + P2) (W + off) n bs (zw (addr! (AddrA.f__tr_stored_block + 0x378))) (sp + -32) Hrd) as AMC.
  specialize (AMC ltac:(lia)).
  specialize (AMC ltac:(lia)).
  specialize (AMC ltac:(lia)).
  specialize (AMC ltac:(lia)).
  specialize (AMC ltac:(lia)).
  specialize (AMC ltac:(intros x Hx; apply MP2; lia)).
  specialize (AMC ltac:(intros Hn0; split;
                      [ apply shz0_shz; [lia | lia | eapply shz0_sub; [exact HSW2 | lia | lia | lia | lia]]
                      | split; [apply shz0_shz; [lia | lia | eapply shz0_sub; [exact HSP2 | lia | lia | lia | lia]]|];
                        split; [ apply (asan_win_rwin M W WL); [exact HWW2 | lia | lia | lia | lia]
                               | apply (asan_win_rwin M PB PBL); [exact HWP2 | lia | lia | lia | lia] ] ])).
  specialize (AMC RTC).
  specialize (AMC HMI2).
  specialize (AMC ltac:(unfold HIGHMEM_LO, AM_STK; lia)).
  specialize (AMC ltac:(lia)).
  specialize (AMC HSKc).
  specialize (AMC ltac:(intros x Hx; apply Hgr2, Hmapf; unfold AM_STK in Hx; lia)).
  specialize (AMC ltac:(unfold AM_STK; lia)).
  specialize (AMC ltac:(unfold AM_STK; lia)).
  specialize (AMC ltac:(apply ret_ok_zwB; [lia | reflexivity])).
  specialize (AMC A1).
  specialize (AMC A2).
  specialize (AMC A10).
  specialize (AMC A11).
  specialize (AMC A12').
  specialize (AMC HRI).
  specialize (AMC ltac:(eapply rng_sub; [exact HRF' | unfold AM_STK; lia | unfold AM_STK; lia])).
  specialize (AMC ltac:(rewrite Hn; exact HRW)).
  specialize (AMC ltac:(rewrite Hn; eapply rng_sub; [exact HRP | lia | lia])).
  specialize (AMC ltac:(intros Hn0; rewrite Hn; split;
                      [ exact HRWs | eapply TrStored6a.wsr_sub; [exact HRPs | lia | lia | lia] ])).
  destruct AMC as (R' & M' & Hms2 & B10 & B2 & Hfr2 & Hag & HSK' & HGR' & HMI').
  (* the memory: memcpy's bytes, and the runtime's stack window *)
  assert (Hbsl' : Z.of_nat (length bs) = len) by (rewrite Hbsl; exact Hn).
  assert (AGW : agree_out [(PB + P2, len)] M (wbytes M (zw (PB + P2)) bs)).
  { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | rewrite Hbsl'; apply sub_franges_here; lia]. }
  assert (HSW0 : stk_shz0 s6a_segs (wbytes M (zw (PB + P2)) bs) (sp + -32) AM_STK).
  { unfold stk_shz0 in *. eapply shz0_agree; [exact AGW | | exact HSKc].
    apply nogap_apart_shadow; [ | unfold AM_STK; lia | unfold AM_STK; lia | unfold AM_STK; lia].
    intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. lia. }
  pose proof (stk_out_tighten _ _ (sp + -32) AM_STK Hag HSW0 HSK'
                ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia) ltac:(lia)) as Hag3.
  assert (HagM : agree_out [(PB + P2, len); (sp + -32 - AM_STK, AM_STK)] M M').
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact AGW|]. intros x [Hx|[]]. left. exact Hx.
    - eapply agree_out_weaken; [exact Hag3|]. intros x [Hx|[]]. right. left. exact Hx. }
  assert (NGM : forall x, in_franges [(PB + P2, len); (sp + -32 - AM_STK, AM_STK)] x -> x < SHB \/ HIGHMEM_LO <= x).
  { intros x [Hx|[Hx|[]]]; cbn in Hx; unfold SHB, HIGHMEM_LO, AM_STK in *; lia. }
  exists R', M'. split.
  { eapply mstepsF_trans; [exact Hms|].
    replace (zw A6A_ASAN_MEMCPY) with ((waddr! AddrA.f___asan_memcpy) : word) in Hms2 by (apply bv_eq; reflexivity).
    replace (zw (addr! (AddrA.f__tr_stored_block + 0x378))) with ((waddr! (AddrA.f__tr_stored_block + 0x378)) : word) in Hms2 by (apply bv_eq; reflexivity).
    exact Hms2. }
  split.
  { assert (HB3 : BR6a F mem0 S p PBL (wbytes M (zw (PB + P2)) bs)
                    (set_pending_buf sb_s2 (arr_blit (ds_pending_buf sb_s2) P2 (ds_window sb_s2) off (Z.of_nat n)))).
    { apply (BR_memcpy_pb _ _ _ _ F mem0 S p PBL HLb M sb_s2 P2 off n bs HB2); [reflexivity | | lia | lia].
      intros j Hj. change (ds_window (TrStored6a.sb_s2 ds len last)) with (ds_window ds). apply HWb. lia. }
    rewrite Hn in HB3. unfold sb_s3.
    apply (BR_agree_far F mem0 S p PBL _ M' _ [(sp + -32 - AM_STK, AM_STK)] HLb HB3 Hag3).
    - intros x [Hx|[]]. cbn in Hx. apply HsubF. unfold AM_STK in Hx. lia.
    - intros x Hx [Hin|[]]. cbn in Hin. unfold dsl_SIZE in Hx. unfold AM_STK in Hin. lia.
    - intros x Hx [Hin|[]]. cbn in Hin. unfold AM_STK in Hin. lia.
    - intros x Hx. apply HGR'.
      destruct (Z_le_gt_dec (PB + P2) (bv_unsigned x)) as [L1|L1];
        [destruct (Z_lt_le_dec (bv_unsigned x) (PB + P2 + len)) as [L2|L2]|].
      + apply MP2. lia.
      + rewrite (AGW x) in Hx; [exact Hx|]. intros [Hin|[]]. cbn in Hin. lia.
      + rewrite (AGW x) in Hx; [exact Hx|]. intros [Hin|[]]. cbn in Hin. lia. }
  split.
  { pose proof HF2 as (F8 & F16 & F24 & F32). unfold TrStored6a.FRMA.
    repeat split.
    4: ((eapply cell_agree_out; [exact HagM | | | | eassumption]);
      first [ intros x Hx [Hin|[Hin|[]]]; cbn in Hx, Hin; unfold AM_STK in Hin; lia | lia | cbn; lia ]).
    3: ((eapply cell_agree_out; [exact HagM | | | | eassumption]);
      first [ intros x Hx [Hin|[Hin|[]]]; cbn in Hx, Hin; unfold AM_STK in Hin; lia | lia | cbn; lia ]).
    2: ((eapply cell_agree_out; [exact HagM | | | | eassumption]);
      first [ intros x Hx [Hin|[Hin|[]]]; cbn in Hx, Hin; unfold AM_STK in Hin; lia | lia | cbn; lia ]).
    1: ((eapply cell_agree_out; [exact HagM | | | | eassumption]);
      first [ intros x Hx [Hin|[Hin|[]]]; cbn in Hx, Hin; unfold AM_STK in Hin; lia | lia | cbn; lia ]).
  }
  split.
  { replace (sp - SB_FRAME6a) with (sp + -32) by (unfold SB_FRAME6a; lia). exact HSK'. }
  split.
  { eapply shz0_agree; [exact HagM | | exact HSS2]. apply nogap_apart_shadow; [exact NGM | | | ]; unfold dsl_SIZE; lia. }
  split; [exact B2|].
  split; [rewrite (Hfr2 8%bv eq_refl), (Hfr 8%bv eq_refl); exact P8|].
  split; [rewrite (Hfr2 9%bv eq_refl), (Hfr 9%bv eq_refl); exact P9|].
  split; [rewrite (Hfr2 18%bv eq_refl), (Hfr 18%bv eq_refl); exact P18|].
  intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
  apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

(** the join: pending += len, then the epilogue *)
Lemma tlA : forall regs regs0 M X,
  BR6a F mem0 S p PBL M X -> ds_pending X = P2 -> FRMA regs0 M ->
  stk_shz0 s6a_segs M (sp - SB_FRAME6a) AM_STK -> shz0 s6a_segs M S dsl_SIZE ->
  getr regs 2 = zw (sp + -32) -> getr regs 8 = zw len -> getr regs 9 = zw (S + 40) ->
  getr regs 18 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  exists R M', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_stored_block + 0x378)) : word) M s6a_rom)
                 (mkst R ra M' s6a_rom)
    /\ BR6a F mem0 S p PBL M' (set_pending X (P2 + len))
    /\ stk_shz0 s6a_segs M' (sp - SB_FRAME6a) AM_STK
    /\ getr R 1 = ra /\ getr R 2 = zw sp /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9
    /\ getr R 18 = getr regs0 18
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs regs0 M X HB HP HF HSK3 HSS3 P2r P8 P9 P18.
  pose proof Fhd_facts as (HF' & NG & NI).
  pose proof HLb as (HS' & HPB' & HD' & H40 & H36 & H44 & HFPB). unfold dsl_SIZE in HS', HD'.
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP).
  unfold mapped, SB_FRAME6a, AM_STK, dsl_SIZE in Hk, HsubF, Hmapf, HdS, HdP.
  pose proof HHI as HHI'. unfold SB_FRAME6a, AM_STK, HIGHMEM_LO in HHI'.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & _ & _ & _ & _). unfold cell in C40. rewrite HP in C40.
  pose proof HF as (F8 & F16 & F24 & F32). unfold cell in F8, F16, F24, F32.
  pose proof HR1A as HRm. pose proof (tsb_hP_range ds) as HPr. pose proof Hbinv as (Hbv & Hbb & Hpend).
  open_ubt HUB.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  assert (HSS3' : shz0 s6a_segs M S 5968) by exact HSS3.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8.
  pose proof (u64_range (getr regs0 9)) as U9. pose proof (u64_range (getr regs0 18)) as U18.
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs tCA 20%nat [false]
      [RVal (ELit 0); RVal (EVar 33); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
      [(2, EAdd (EVar 35) (ELit (-32))); (8, EVar 34); (9, EAdd (EVar 32) (ELit 40));
       (18, EAdd (EShr (EAdd (EVar 32) (ELit 40)) 3) (ELit 2147450880))]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 32); (35%nat, 2 ^ 63); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
       (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
      NoRegions [S; P2; len; sp; bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9);
                 bv_unsigned (getr regs0 18)] NoVals F0 F0' RNG
      (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
  6: (ob_acc; try solve [side_closer]). 5: (rg_open; first [ solve [apply sh_bndB; lia] | (rg_rest; try solve [side_closer]) ]). 4: (ob_fb; try solve [side_closer]).
  3: (ob_vb; try solve [side_closer]). 2: (ob_pins; try solve [side_closer]). 1: (ob_sc; try solve [side_closer]).
  all: try solve [side_closer].
  exists R, (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 (P2 + len))). split; [exact Hms|].
  split; [exact (BR_st_pending _ _ _ _ F mem0 S p PBL HLb M X (P2 + len) HB)|].
  split.
  { assert (AGS : agree_out [(S + 40, 8)] M (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 (P2 + len)))).
    { apply agree_out_wbytes;
        [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; change (Z.of_nat 8) with 8; lia
        | rewrite length_Z_to_le_bytes; change (Z.of_nat 8) with 8; apply sub_franges_here; lia]. }
    unfold stk_shz0 in *. eapply shz0_agree; [exact AGS | | exact HSK3].
    apply nogap_apart_shadow; [ | unfold SB_FRAME6a, AM_STK; lia | unfold AM_STK; lia | unfold SB_FRAME6a, AM_STK; lia].
    intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. lia. }
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (2%bv : reg) as A2. symex_reg HR (8%bv : reg) as A8.
  symex_reg HR (9%bv : reg) as A9. symex_reg HR (18%bv : reg) as A18.
  split; [exact A1|]. split; [exact A2|]. split; [exact A8|]. split; [exact A9|]. split; [exact A18|].
  exact Hfr.
Qed.

(** the whole function: the head, the copy (or not), the join and the epilogue *)
Theorem tr_stored_block_runA : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m', mstepsF s6a_segs RNG (mkst regs (zw A6A_TR_STORED_BLOCK) mem s6a_rom) (mkst R ra m' s6a_rom)
    /\ BR6a F mem0 S p PBL m' (tr_stored_block ds buf len last)
    /\ stk_shz0 s6a_segs m' (sp - SB_FRAME6a) AM_STK
    /\ (forall r : reg, reg_in r SB_CLOB6a = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P11 P12 P13 P2r P1.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  destruct (hdA regs P10 P11 P12 P13 P2r P1)
    as (R1 & M1 & Hms1 & HB1 & HF1 & Hag1 & Hgr1 & Q2 & Q8 & Q9 & Q18 & Q10 & Q13 & Q11 & Hfr1).
  destruct (mid_factsA M1 Hag1 Hgr1) as (_ & _ & HSS1 & _ & _ & HSK1).
  assert (HJ : exists R2 M2 X,
      mstepsF s6a_segs RNG (mkst R1 ((waddr! (AddrA.f__tr_stored_block + 0x350)) : word) M1 s6a_rom)
        (mkst R2 ((waddr! (AddrA.f__tr_stored_block + 0x378)) : word) M2 s6a_rom)
      /\ BR6a F mem0 S p PBL M2 X /\ ds_pending X = P2 /\ FRMA regs M2
      /\ stk_shz0 s6a_segs M2 (sp - SB_FRAME6a) AM_STK /\ shz0 s6a_segs M2 S dsl_SIZE
      /\ getr R2 2 = zw (sp + -32) /\ getr R2 8 = zw len /\ getr R2 9 = zw (S + 40)
      /\ getr R2 18 = zw ((S + 40) / 2 ^ 3 + 2147450880)
      /\ (forall r : reg, reg_in r mc_clob = false -> getr R2 r = getr R1 r)
      /\ set_pending X (P2 + len) = tr_stored_block ds buf len last).
  { destruct (Z.eq_dec len 0) as [L0|L0].
    - destruct (mid0A R1 M1 L0 Q8) as (R2 & Hms2 & Hfr2).
      exists R2, M1, sb_s2. split; [exact Hms2|]. split; [exact HB1|].
      split; [reflexivity|]. split; [exact HF1|]. split; [exact HSK1|]. split; [exact HSS1|].
      split; [rewrite (Hfr2 2%bv eq_refl); exact Q2|]. split; [rewrite (Hfr2 8%bv eq_refl); exact Q8|].
      split; [rewrite (Hfr2 9%bv eq_refl); exact Q9|]. split; [rewrite (Hfr2 18%bv eq_refl); exact Q18|].
      split; [intros r _; apply Hfr2; reflexivity|].
      rewrite tr_stored_block_eq by lia. unfold tsb_tail, TrStored6a.sb_s2.
      replace (negb (len =? 0)) with false by (rewrite L0; reflexivity).
      st_eq; reflexivity.
    - destruct (Hsrc L0) as (off & Hbuf & _).
      destruct (mcA R1 regs M1 off HB1 HF1 Hag1 Hgr1 Q2 Q8 Q9 Q18 Q10 Q13 Q11 L0 Hbuf)
        as (R2 & M2 & Hms2 & HB2 & HF2 & HSK2 & HSS2 & B2 & B8 & B9 & B18 & Hfr2).
      exists R2, M2, (sb_s3 off). split; [exact Hms2|]. split; [exact HB2|].
      split; [reflexivity|]. split; [exact HF2|]. split; [exact HSK2|]. split; [exact HSS2|].
      split; [exact B2|]. split; [exact B8|]. split; [exact B9|]. split; [exact B18|]. split; [exact Hfr2|].
      rewrite tr_stored_block_eq by lia. unfold tsb_tail, sb_s3, TrStored6a.sb_s2.
      replace (negb (len =? 0)) with true by (symmetry; apply Bool.negb_true_iff, Z.eqb_neq; exact L0).
      rewrite Hbuf. st_eq; reflexivity. }
  destruct HJ as (R2 & M2 & X & Hms2 & HB2 & HP2 & HF2 & HSK2 & HSS2 & B2 & B8 & B9 & B18 & Hfr2 & HX).
  destruct (tlA R2 regs M2 X HB2 HP2 HF2 HSK2 HSS2 B2 B8 B9 B18)
    as (R3 & M3 & Hms3 & HB3 & HSK3 & E1 & E2 & E8 & E9 & E18 & Hfr3).
  exists R3, M3. split.
  { replace (zw A6A_TR_STORED_BLOCK) with ((waddr! AddrA.f__tr_stored_block) : word) by (apply bv_eq; reflexivity).
    eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
  split; [rewrite <- HX; exact HB3|].
  split; [exact HSK3|].
  apply (frame_fix R3 regs 2%bv); [rewrite E2; symmetry; exact P2r|].
  apply (frame_fix R3 regs 8%bv); [exact E8|].
  apply (frame_fix R3 regs 9%bv); [exact E9|].
  apply (frame_fix R3 regs 18%bv); [exact E18|].
  apply (frame_fix R3 regs 1%bv); [rewrite E1; symmetry; exact P1|].
  intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

End WalkSB2.

Theorem tr_stored_block_run6aF_ok : tr_stored_block_run6aF.
Proof.
  unfold tr_stored_block_run6aF. intros. eapply tr_stored_block_runA; eassumption.
Qed.

End FXG.
