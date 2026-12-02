(*                        (              ; api r2         , ASan pin         , lps         ), EDITION 2, SUPERSEDES
                                    (proofs only; every statement of edition 1 unchanged; new names added only):
   D17b/DUA/Tr2/D6A/InitBlk6a.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/D6A/InitBlk6a.v (0 replay lines;
   BYTECMP: the zlib functions of api-driver.asan are RELOC-UB, same size as 11-15), then            's substall
   hand rows (declines_a1's real rows),            and           ; the 11-15 AddrA sums are kept as written.
   Hand row: Hypothesis HRI's 11-15 image range literal (decimals) is the span form rng RNG AddrA.img_lo (AddrA.img_hi -
   AddrA.img_lo) (                 ). relabel_a1 kept the .got alias AddrA.a___asan_memcpy_2 (ANAME-GOT: in r2 it is still
   the slot holding the address of __asan_shadow_memory_dynamic_address).      (proof only): (1)                       
   div_lia0 and side_closer's division branch first try keep_arith (only the Z-arithmetic facts) before
   Z.div_mod_to_equations, the 11-15 tactics as the fallback; (2) the OPEN-ASSERT split: a text-local symexF_open
   (E1/SymEx2F.symexF word for word, its six asserts left open) with       's L1SymSplitE1 closers; (3) the RUN SPLIT:
   ib_unrollA's 312-instruction walk as 8 segment lemmas ib_seg1A .. ib_seg8A at field boundaries (                    ),
   ib_unrollA their composition, its statement unchanged. Edition 1's run-320 sentence (108.9 s u at first, 37 s after
   (1)) is gone; no sentence over 2.0 s u. Same names. *)
(* reloc14 3924e93f2aadd3e34296df25374addb8 *)
(* unit-d            (ASan trees.c,           /       ): init_block on the dsl ASan image in the footprint form, part 1:
   the prologue (a 16-byte frame that saves ra, the shadow base) and the shadow-checked loop that zeroes dyn_ltree's
   286 Freq fields. D6U/TrSmall6u's ib_pro / zstep1 / zloop re-run through E1/SymEx2F's symexF with TrSmallF6a's
   footprint hook. The frame is 16 bytes plus __asan_memset's stack window (AM_STK), which init_block's tail calls.
   r1 (unit-d, S17): the shadow base's GOT slot / variable and __asan_memset's address through AddrA's names (the
   same numerals at set 16), not typed. REPLACE on 65396b06. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a TreesApi6a TrApi6a ShadowE1 ShadowSym TrSmall6a TrInitApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TrAlign6a Callee6a CalleeFk6a CalleeF6a DeflKitA6a DeflKitF6a RtCellsA DKBase6a.
(*                   (s3's ask, board       ): TrStored6aB was required here only for mem_inv_agreeA; the lemma has
   a local copy below, so init_block (and _tr_init, D6A/TrInit6a) no longer wait for _tr_stored_block's walk *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require TrSmall6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require L1SymSplitE1.   (*                         's open-assert closers, qualified only *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** mem_inv across a change of bytes that were there (TrStored6aB.mem_inv_agreeA's statement and proof) *)
Lemma mem_inv_agreeA : forall (Fc : franges) (m m' : word -> option byte),
  Mem.mem_inv s6a_segs m -> agree_out Fc m m' ->
  (forall x : word, in_franges Fc (bv_unsigned x) -> m x <> None) ->
  Mem.mem_inv s6a_segs m'.
Proof.
  intros Fc m m' Hinv Hag Hm a b Ha.
  destruct (m a) eqn:E.
  - exact (Hinv a b0 E).
  - exfalso. assert (Hn : ~ in_franges Fc (bv_unsigned a)) by (intro H; exact (Hm a H E)).
    rewrite (Hag a Hn), E in Ha. discriminate.
Qed.

Section WalkIB.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ra : word) (sp : Z) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).
(* init_block's own writes: the state and its 16-byte frame *)
Local Abbreviation GIF := ([(S, 5968); (sp - 16, 16)] : franges).

Hypothesis Hret : ret_ok ra.
Hypothesis HLb : BRH F S p PBL.
Hypothesis HFS : sub_franges F S dsl_SIZE.
Hypothesis HUB : UBT S p.
Hypothesis HSB : shbase_ok s6a_segs mem.
Hypothesis HSS : shz0 s6a_segs mem S dsl_SIZE.
Hypothesis HAS : amem_rng S dsl_SIZE.
Hypothesis HCF : call_frame F mem S PB PBL sp IB_FRAME6a.
Hypothesis HSPH : HIGHMEM_LO + IB_FRAME6a <= sp.
Hypothesis HSP47 : sp <= 2 ^ 47.
Hypothesis HRI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Hypothesis HRF : rng RNG (sp - IB_FRAME6a) IB_FRAME6a.
Hypothesis HRS : rng RNG S dsl_SIZE.
Hypothesis HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)).

Lemma HRF' : rng RNG (sp - 16) 16.
Proof. eapply rng_sub; [exact HRF | unfold IB_FRAME6a, Callee6a.AM_STK; lia | unfold IB_FRAME6a, Callee6a.AM_STK; lia]. Qed.
Lemma HRS' : rng RNG S 5968.
Proof. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRSs]. Qed.

(* the state's shadow is not among init_block's writes: it holds in every memory that agrees with the entry one
   outside the state and the frame *)
Lemma shz0_GI : forall m, agree_out GIF mem m -> shz0 s6a_segs m S dsl_SIZE.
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
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) => eapply (rng_acc_litZ _ _ _ _ _ _ HRSd); [reflexivity | lia | div_lia0]
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
      | context [S] => acc_by HRS'
      | _ => acc_by HRI
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; f_equal; lia end
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc ].

Definition ibC : cfg :=
  CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_init_block + 0x34)); (addr! (AddrA.f_init_block + 0x70)); (addr! AddrA.f___asan_memset)] [].
Definition ibVB : bounds := [(32%nat, 2 ^ 63); (33%nat, 300); (34%nat, 2 ^ 63); (35%nat, 300); (36%nat, 2 ^ 64)].

Local Ltac run fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in ibVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs ibC fuel dirs rdv pinsv vbv NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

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
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs ibC fuel dirs rdv pinsv vbv NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

Local Ltac lreg HR :=
  let A := fresh "A" in
  lazymatch goal with |- getr ?R ?r = _ =>
    symex_reg HR r as A; rewrite A;
    first [reflexivity | assumption | f_equal; lia | rewrite zw_u; reflexivity | rewrite zw_u; assumption]
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

(* the loop's registers at its head, k fields done *)
Definition IREGSA (R : bvmap 5 word) (k : Z) : Prop :=
  getr R 10 = zw S /\ getr R 11 = zw (S + 5900) /\ getr R 12 = zw (S + 2504) /\ getr R 14 = zw 2147450880
  /\ getr R 13 = zw (S + 212 + 4 * k) /\ getr R 15 = zw (S + 212 + 4 * k) /\ getr R 16 = zw (286 - k)
  /\ getr R 2 = zw (sp - 16) /\ getr R 1 = ra.
Definition IPINSA : list (Z * expr) :=
  [(10, EVar 32); (11, EAdd (EVar 32) (ELit 5900)); (12, EAdd (EVar 32) (ELit 2504)); (14, ELit 2147450880);
   (13, EAdd (EAdd (EVar 32) (ELit 212)) (EShl (EVar 33) 2)); (15, EAdd (EAdd (EVar 32) (ELit 212)) (EShl (EVar 33) 2));
   (16, EVar 35); (2, EVar 34)].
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
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end ]).
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

(* the prologue: the frame's ra store, the shadow base, the loop's registers *)
Lemma ib_proA : forall regs m s,
  BRm m s -> agree_out GIF mem m -> shbase_ok s6a_segs m -> mapped m (sp - IB_FRAME6a) IB_FRAME6a ->
  getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
  exists R m1,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_init_block) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_init_block + 0x34)) : word) m1 s6a_rom)
    /\ BRm m1 s /\ agree_out GIF mem m1 /\ IREGSA R 0
    /\ rdn s6a_segs m1 (zw (sp + -8)) 8 = Some (Z_to_le_bytes 8 (bv_unsigned ra))
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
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
  assert (G1' : rdn s6a_segs m (zw (0 + AddrA.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrA.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs m (zw (0 + AddrA.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  Time run 13%nat (@nil bool) [RVal (ELit AddrA.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880)] [(10, EVar 32); (2, EVar 34)] [S; 0; sp; 286].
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
  BRm m s -> agree_out GIF mem m -> Z.of_nat k < 286 -> IREGSA regs (Z.of_nat k) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_init_block + 0x34)) : word) m s6a_rom)
           (mkst R (if Z.of_nat k + 1 =? 286 then ((waddr! (AddrA.f_init_block + 0x70)) : word)
                    else ((waddr! (AddrA.f_init_block + 0x34)) : word)) m' s6a_rom)
    /\ BRm m' (set_tree_fc s TL (arr_set (tree_fc s TL) (Z.of_nat k) (wrap16 0)))
    /\ agree_out GIF mem m' /\ IREGSA R (Z.of_nat k + 1) /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s k HB Hag Hk HI. pose proof HI as (P10 & P11 & P12 & P14 & P13 & P15 & P16 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  assert (FIN : forall R (pc : word) a,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_init_block + 0x34)) : word) m s6a_rom)
            (mkst R pc (wbytes m (zw a) (Z_to_le_bytes 2 0)) s6a_rom) ->
    a = S + 212 + 4 * Z.of_nat k -> IREGSA R (Z.of_nat k + 1) ->
    (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r) ->
    exists R' m',
      mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_init_block + 0x34)) : word) m s6a_rom) (mkst R' pc m' s6a_rom)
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
  - run 10%nat [false; false] [RVal (ELit 0)] IPINSA [S; Z.of_nat k; sp - 16; 286 - Z.of_nat k].
    lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ (wbytes _ (zw ?a) _) _) =>
      apply (FIN R _ a Hms); [lia | ltregs HR | fr_weak Hfr] end.
  - run 9%nat [false; true] [RVal (ELit 0)] IPINSA [S; Z.of_nat k; sp - 16; 286 - Z.of_nat k].
    lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ (wbytes _ (zw ?a) _) _) =>
      apply (FIN R _ a Hms); [lia | ltregs HR | fr_weak Hfr] end.
Qed.

(* the loop: j trips from field k to the last *)
Lemma zloopA : forall j (k : nat) regs m s,
  (Z.of_nat k + Z.of_nat j = 286)%Z -> (0 < j)%nat ->
  BRm m (TrSmall6u.zst s TL k) -> agree_out GIF mem m -> IREGSA regs (Z.of_nat k) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_init_block + 0x34)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_init_block + 0x70)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst s TL (k + j)) /\ agree_out GIF mem m' /\ IREGSA R 286 /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  induction j as [|j IH]; intros k regs m s Hkj Hj HB Hag HI; [lia|].
  destruct (zstep1A regs m (TrSmall6u.zst s TL k) k HB Hag ltac:(lia) HI)
    as (R1 & m1 & Hms1 & HB1 & Hag1 & HI1 & HS1 & HF1).
  rewrite TrSmall6u.zst_S in HB1.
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
  BRm m s -> 0 <= i < tsize t -> a = S + toff t + 4 * i ->
  BRm (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_tree_fc s t (arr_set (tree_fc s t) i (wrap16 v))).
Proof. intros m s t i v a HB Hi ->. apply (BR_st_fc _ _ _ _ F mem0 S p PBL HLb HFS); assumption. Qed.

(* D6U/TrSmall6u's ib_zero_step / ib_fwd over BR6a: the zeroed fields as zst steps, END_BLOCK's Freq, sym_next *)
Local Ltac ib_zero_step M1 t c base :=
  lazymatch goal with
  | H1 : BR _ _ _ _ ?F ?mem0 ?S ?p ?PBL M1 ?s1 |- _ =>
      lazymatch s1 with
      | TrSmall6u.zst _ t _ => idtac
      | _ => rewrite <- (TrSmall6u.zst_0 s1 t) in H1
      end
  end;
  lazymatch goal with
  | H1 : BR _ _ _ _ ?F ?mem0 ?S ?p ?PBL M1 ?s1 |- _ =>
      lazymatch s1 with
      | TrSmall6u.zst ?b t ?k =>
          let H2 := fresh "HBR" in
          let i := eval vm_compute in ((c - base) / 4)%Z in
          lazymatch goal with
          | H : context [wbytes M1 (zw ?a) (Z_to_le_bytes 2 ?v)] |- _ =>
              pose proof (BR_st_fc_atA M1 s1 t i v a H1 ltac:(cbn; lia) ltac:(cbn [toff]; lia)) as H2
          end;
          rewrite (TrSmall6u.zst_S' b t k i ltac:(reflexivity)) in H2; clear H1
      end
  end.
Local Ltac ib_fwd HB M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes ?w ?v) =>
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
      | H1 : BR _ _ _ _ ?F ?mem0 ?S ?p ?PBL M1 ?s1 |- _ =>
          let H2 := fresh "HBR" in
          lazymatch c with
          | 5900 => pose proof (BR_st_sym_next _ _ _ _ F mem0 S p PBL HLb HFS M1 s1 v H1) as H2
          | 1236 => pose proof (BR_st_fc_atA M1 s1 TL 256 v a H1 ltac:(cbn; lia) ltac:(cbn [toff]; lia)) as H2
          end;
          clear H1
      end end end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.

Definition ib_mid (s : deflate_state) : deflate_state :=
  let s3 := TrSmall6u.zst (TrSmall6u.zst s TD 30) TB 19 in
  set_sym_next (set_tree_fc s3 TL (arr_set (tree_fc s3 TL) 256 (wrap16 1))) 0.

(*             (     /     , proof only;                  ): ib_unrollA's one 312-instruction walk as 8 SEGMENT
   LEMMAS at field boundaries (6 shadow-checked stores each, the last 9: TB 18, END_BLOCK, sym_next), as zstep1A does one
   loop trip; each segment runs symexF_open with one sentence per assert. IREGSB = the registers the unrolled part reads
   (a0 a1 a2 a4 sp) and ra; a3 / a5 / a6 are scratch there. ib_unrollA's statement is unchanged. *)
Definition IREGSB (R : bvmap 5 word) : Prop :=
  getr R 10 = zw S /\ getr R 11 = zw (S + 5900) /\ getr R 12 = zw (S + 2504) /\ getr R 14 = zw 2147450880
  /\ getr R 2 = zw (sp - 16) /\ getr R 1 = ra.
Definition IPINSB : list (Z * expr) :=
  [(10, EVar 32); (11, EAdd (EVar 32) (ELit 5900)); (12, EAdd (EVar 32) (ELit 2504)); (14, ELit 2147450880);
   (2, EVar 33)].
Definition ibVBB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 64)].

Definition ib1C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_init_block + 0xfc))] [].
Definition ib2C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_init_block + 0x18c))] [].
Definition ib3C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_init_block + 0x21c))] [].
Definition ib4C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_init_block + 0x2ac))] [].
Definition ib5C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_init_block + 0x33c))] [].
Definition ib6C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_init_block + 0x3cc))] [].
Definition ib7C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_init_block + 0x45c))] [].
Definition ib8C : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f___asan_memset))] [].

Local Ltac run_segB C fuel dirs rds :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in IPINSB in
  let vbv := eval vm_compute in ibVBB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vbv NoRegions [S; sp - 16] NoVals F0 F0' RNG (mkst regs pc m s6a_rom)
      R HR Hfr Hms
  end.

Lemma ib_seg1A : forall regs m s,
  BRm m (s) -> agree_out GIF mem m -> IREGSB regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_init_block + 0x70)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_init_block + 0xfc)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst s TD 6) /\ agree_out GIF mem m' /\ IREGSB R
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as (P10 & P11 & P12 & P14 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib1C 40%nat (repeat false 6) (repeat (RVal (ELit 0)) 6).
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
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

Lemma ib_seg2A : forall regs m s,
  BRm m (TrSmall6u.zst s TD 6) -> agree_out GIF mem m -> IREGSB regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_init_block + 0xfc)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_init_block + 0x18c)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst s TD 12) /\ agree_out GIF mem m' /\ IREGSB R
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as (P10 & P11 & P12 & P14 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib2C 40%nat (repeat false 6) (repeat (RVal (ELit 0)) 6).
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
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

Lemma ib_seg3A : forall regs m s,
  BRm m (TrSmall6u.zst s TD 12) -> agree_out GIF mem m -> IREGSB regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_init_block + 0x18c)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_init_block + 0x21c)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst s TD 18) /\ agree_out GIF mem m' /\ IREGSB R
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as (P10 & P11 & P12 & P14 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib3C 40%nat (repeat false 6) (repeat (RVal (ELit 0)) 6).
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
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

Lemma ib_seg4A : forall regs m s,
  BRm m (TrSmall6u.zst s TD 18) -> agree_out GIF mem m -> IREGSB regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_init_block + 0x21c)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_init_block + 0x2ac)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst s TD 24) /\ agree_out GIF mem m' /\ IREGSB R
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as (P10 & P11 & P12 & P14 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib4C 40%nat (repeat false 6) (repeat (RVal (ELit 0)) 6).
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
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

Lemma ib_seg5A : forall regs m s,
  BRm m (TrSmall6u.zst s TD 24) -> agree_out GIF mem m -> IREGSB regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_init_block + 0x2ac)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_init_block + 0x33c)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst s TD 30) /\ agree_out GIF mem m' /\ IREGSB R
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as (P10 & P11 & P12 & P14 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib5C 40%nat (repeat false 6) (repeat (RVal (ELit 0)) 6).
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
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

Lemma ib_seg6A : forall regs m s,
  BRm m (TrSmall6u.zst s TD 30) -> agree_out GIF mem m -> IREGSB regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_init_block + 0x33c)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_init_block + 0x3cc)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst (TrSmall6u.zst s TD 30) TB 6) /\ agree_out GIF mem m' /\ IREGSB R
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as (P10 & P11 & P12 & P14 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib6C 40%nat (repeat false 6) (repeat (RVal (ELit 0)) 6).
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
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

Lemma ib_seg7A : forall regs m s,
  BRm m (TrSmall6u.zst (TrSmall6u.zst s TD 30) TB 6) -> agree_out GIF mem m -> IREGSB regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_init_block + 0x3cc)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_init_block + 0x45c)) : word) m' s6a_rom)
    /\ BRm m' (TrSmall6u.zst (TrSmall6u.zst s TD 30) TB 12) /\ agree_out GIF mem m' /\ IREGSB R
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as (P10 & P11 & P12 & P14 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib7C 40%nat (repeat false 6) (repeat (RVal (ELit 0)) 6).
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
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

Lemma ib_seg8A : forall regs m s,
  BRm m (TrSmall6u.zst (TrSmall6u.zst s TD 30) TB 12) -> agree_out GIF mem m -> IREGSB regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_init_block + 0x45c)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f___asan_memset)) : word) m' s6a_rom)
    /\ BRm m' (ib_mid s) /\ agree_out GIF mem m' /\ (getr R 10 = zw (S + 5912) /\ getr R 11 = zw 0 /\ getr R 12 = zw 20
       /\ getr R 1 = zw (AddrA.f_init_block + 0x54c) /\ getr R 2 = zw (sp - 16))
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB Hag HI. pose proof HI as (P10 & P11 & P12 & P14 & P2 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  pose proof (shz0_GI m Hag) as HSSm. assert (HSS' : shz0 s6a_segs m S 5968) by exact HSSm.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  pose proof HCF as (Hk' & _ & _ & HdS & _). unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk', HdS.
  unfold IB_FRAME6a, Callee6a.AM_STK in HSPH.
  run_segB ib8C 64%nat (repeat false 9) (repeat (RVal (ELit 0)) 9).
  6: (obF_acc; scm).
  5: (L1SymSplitE1.l1sx_ob_sok; scm).
  4: (L1SymSplitE1.l1sx_ob_fb; scm).
  3: (L1SymSplitE1.l1sx_ob_vb; scm).
  2: (L1SymSplitE1.l1sx_ob_pins; scm).
  1: (L1SymSplitE1.l1sx_ob_sc; scm).
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      ib_fwd HB M; exists R, M; split; [exact Hms|]; clear Hms;
      split; [unfold ib_mid; cbv zeta; lazymatch goal with H : BR _ _ _ _ _ _ _ _ _ M _ |- _ => exact H end|];
      split; [| split; [repeat split; lreg HR | split; [| fr_weak Hfr]]]
  end.
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    exact Hag.
  - repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                    | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]).
    apply agree_out_refl.
Qed.

Lemma ib_unrollA : forall regs m s,
  BRm m s -> agree_out GIF mem m -> IREGSA regs 286 ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_init_block + 0x70)) : word) m s6a_rom)
            (mkst R ((waddr! AddrA.f___asan_memset) : word) m' s6a_rom)
    /\ BRm m' (ib_mid s) /\ agree_out GIF mem m'
    /\ getr R 10 = zw (S + 5912) /\ getr R 11 = zw 0 /\ getr R 12 = zw 20
    /\ getr R 1 = zw (AddrA.f_init_block + 0x54c) /\ getr R 2 = zw (sp - 16)
    /\ agree_out [(S, 5968)] m m'
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  (*             (     /     , proof only): the 11-15 walk as the composition of the 8 segment lemmas above *)
  intros regs m s HB Hag HI.
  assert (HIB : IREGSB regs).
  { destruct HI as (P10 & P11 & P12 & P14 & _ & _ & _ & P2 & P1). unfold IREGSB. repeat split; assumption. }
  destruct (ib_seg1A regs m s HB Hag HIB) as (R1 & m1 & Hms1 & HB1 & Hag1 & HI1 & HS1 & HF1).
  destruct (ib_seg2A R1 m1 s HB1 Hag1 HI1) as (R2 & m2 & Hms2 & HB2 & Hag2 & HI2 & HS2 & HF2).
  destruct (ib_seg3A R2 m2 s HB2 Hag2 HI2) as (R3 & m3 & Hms3 & HB3 & Hag3 & HI3 & HS3 & HF3).
  destruct (ib_seg4A R3 m3 s HB3 Hag3 HI3) as (R4 & m4 & Hms4 & HB4 & Hag4 & HI4 & HS4 & HF4).
  destruct (ib_seg5A R4 m4 s HB4 Hag4 HI4) as (R5 & m5 & Hms5 & HB5 & Hag5 & HI5 & HS5 & HF5).
  destruct (ib_seg6A R5 m5 s HB5 Hag5 HI5) as (R6 & m6 & Hms6 & HB6 & Hag6 & HI6 & HS6 & HF6).
  destruct (ib_seg7A R6 m6 s HB6 Hag6 HI6) as (R7 & m7 & Hms7 & HB7 & Hag7 & HI7 & HS7 & HF7).
  destruct (ib_seg8A R7 m7 s HB7 Hag7 HI7) as (R8 & m8 & Hms8 & HB8 & Hag8 & (Q10 & Q11 & Q12 & Q1 & Q2) & HS8 & HF8).
  exists R8, m8.
  split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|]; eapply mstepsF_trans; [exact Hms3|]; eapply mstepsF_trans; [exact Hms4|]; eapply mstepsF_trans; [exact Hms5|]; eapply mstepsF_trans; [exact Hms6|]; eapply mstepsF_trans; [exact Hms7|]; exact Hms8|].
  split; [exact HB8|]. split; [exact Hag8|].
  split; [exact Q10|]. split; [exact Q11|]. split; [exact Q12|]. split; [exact Q1|]. split; [exact Q2|].
  split; [eapply agree_out_trans; [exact HS1|]; eapply agree_out_trans; [exact HS2|]; eapply agree_out_trans; [exact HS3|]; eapply agree_out_trans; [exact HS4|]; eapply agree_out_trans; [exact HS5|]; eapply agree_out_trans; [exact HS6|]; eapply agree_out_trans; [exact HS7|]; exact HS8|].
  intros r Hr. rewrite (HF8 r Hr), (HF7 r Hr), (HF6 r Hr), (HF5 r Hr), (HF4 r Hr), (HF3 r Hr), (HF2 r Hr), (HF1 r Hr).
  reflexivity.
Qed.

(* ---- the tail: __asan_memset(S + 5912, 0, 20) for opt_len / static_len / matches, then the return ---- *)
Hypothesis AMEMSET : CalleeFk6a.asan_memset_run6aFk.
Hypothesis HRT : RtCellsA.rt_cellsA mem.
Hypothesis HMI : Mem.mem_inv s6a_segs mem.
Hypothesis HSTK : StackA.stk_shz0 s6a_segs mem (sp - 16) Callee6a.AM_STK.
Hypothesis HRWS : DeflKitA6a.rwin mem S dsl_SIZE.
Hypothesis HWSR : CalleeF6a.win_shad_rng RNG S dsl_SIZE.
Hypothesis HNI : forall x, S <= x < S + dsl_SIZE -> ~ (DKBase6a.IMG6A_LO <= x < DKBase6a.IMG6A_HI).
Hypothesis HMS0 : mapped mem S dsl_SIZE.

(* BR across a change inside F that misses the state and the pending buffer *)
Lemma BR_winA : forall m m' s G,
  BRm m s -> agree_out G m m' -> (forall x, in_franges G x -> in_franges F x) ->
  disj_franges G S dsl_SIZE -> disj_franges G PB PBL -> (forall x, m x <> None -> m' x <> None) -> BRm m' s.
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
  wbytes (wbytes (wbytes M (zw (S + 5912)) (Z_to_le_bytes 8 0)) (zw (S + 5920)) (Z_to_le_bytes 8 0))
    (zw (S + 5928)) (Z_to_le_bytes 4 0).
Lemma T20_lookup : forall M x,
  T20 M x = if (S + 5912 <=? bv_unsigned x) && (bv_unsigned x <? S + 5932) then Some (MemFill.ms_bb 0) else M x.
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

Lemma ib_tailA : forall regs M s,
  BRm M (ib_mid s) -> agree_out GIF mem M ->
  rdn s6a_segs M (zw (sp + -8)) 8 = Some (Z_to_le_bytes 8 (bv_unsigned ra)) ->
  getr regs 10 = zw (S + 5912) -> getr regs 11 = zw 0 -> getr regs 12 = zw 20 ->
  getr regs 1 = zw (AddrA.f_init_block + 0x54c) -> getr regs 2 = zw (sp - 16) ->
  exists R M',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memset) : word) M s6a_rom) (mkst R ra M' s6a_rom)
    /\ BRm M' (set_matches (set_static_len (set_opt_len (ib_mid s) 0) 0) 0)
    /\ getr R 2 = zw sp /\ getr R 1 = ra
    /\ StackA.stk_shz0 s6a_segs M' (sp - 16) Callee6a.AM_STK
    /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr regs r).
Proof.
  intros regs M s HB Hag Hra P10 P11 P12 P1 P2.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & MP & HGR). unfold mapped, dsl_SIZE in MS.
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP).
  unfold mapped, IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk, HsubF, Hmapf, HdS, HdP.
  pose proof HSPH as HSPH'. unfold IB_FRAME6a, Callee6a.AM_STK, HIGHMEM_LO in HSPH'.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
  assert (GAPP : forall x, in_franges GIF x -> x < SHB \/ HIGHMEM_LO <= x).
  { intros x [H|[H|[]]]; unfold SHB, HIGHMEM_LO; lia. }
  assert (GIMG : forall x, in_franges GIF x -> ~ (DKBase6a.IMG6A_LO <= x < DKBase6a.IMG6A_HI)).
  { intros x [H|[H|[]]]; [apply HNI; unfold dsl_SIZE; lia | unfold DKBase6a.IMG6A_LO, DKBase6a.IMG6A_HI; lia]. }
  assert (GMAP : forall x : word, in_franges GIF (bv_unsigned x) -> mem x <> None).
  { intros x [H|[H|[]]]; [apply HMS0; unfold dsl_SIZE; lia | apply Hmapf; lia]. }
  pose proof (DeflKitA6a.rt_cellsA_agree GIF mem M HRT Hag GIMG) as RTM.
  pose proof (mem_inv_agreeA GIF mem M HMI Hag GMAP) as MIM.
  assert (STKM : StackA.stk_shz0 s6a_segs M (sp - 16) 4096).
  { eapply (stk_shz0_agree s6a_segs GIF mem M); [exact Hag | | exact HSTK].
    apply DeflKitA6a.nogap_apart_shadow; [exact GAPP | lia | lia | lia]. }
  assert (MAPK : mapped M (sp - 16 - 4096) 4096).
  { intros x Hx. rewrite (Hag x) by (intros [H|[H|[]]]; lia). apply Hmapf. lia. }
  assert (SHZ : shz s6a_segs M (S + 5912) 20).
  { apply shz0_shz; [lia | lia|]. eapply DeflKitA6a.shz0_sub; [exact (shz0_GI M Hag) | unfold dsl_SIZE; lia..]. }
  assert (WIN : Callee6a.asan_win M (S + 5912) 20).
  { apply (DeflKitA6a.asan_win_rwin M S dsl_SIZE); [eapply DeflKitA6a.rwin_agree; [exact HRWS | exact Hag | exact GAPP]
                                                   | unfold dsl_SIZE; lia..]. }
  destruct (AMEMSET RNG M regs (S + 5912) 0 20 (zw (AddrA.f_init_block + 0x54c)) (sp - 16)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply MS; lia) ltac:(intros _; split; assumption)
              RTM MIM ltac:(unfold Callee6a.AM_STK, HIGHMEM_LO; lia) ltac:(lia) STKM MAPK
              ltac:(unfold Callee6a.AM_STK; lia) ltac:(apply ret_ok_even; reflexivity) P1 P2 P10 P11 P12
              HRI ltac:(eapply rng_sub; [exact HRF | unfold IB_FRAME6a, Callee6a.AM_STK; lia | unfold IB_FRAME6a, Callee6a.AM_STK; lia])
              ltac:(eapply rng_sub; [exact HRS | unfold dsl_SIZE; lia | unfold dsl_SIZE; lia])
              ltac:(intros _; eapply DeflKitF6a.wsr_subK; [exact HWSR | lia | lia | unfold dsl_SIZE; lia]))
    as (R1 & M1 & Hms1 & R10 & R2 & Hfr1 & Hfill & HagM & HSTK1 & HGR1 & HMI1).
  replace (zw AddrA.f___asan_memset) with ((waddr! AddrA.f___asan_memset) : word) in Hms1 by (apply bv_eq; reflexivity).
  replace (zw (AddrA.f_init_block + 0x54c)) with ((waddr! (AddrA.f_init_block + 0x54c)) : word) in Hms1
    by (apply bv_eq; reflexivity).
  (* memset as the three scalar stores: the same bytes in [S + 5912, S + 5932), the rest untouched outside its stack *)
  assert (AGT : agree_out (StackA.stk_out (sp - 16) Callee6a.AM_STK) (T20 M) M1).
  { intros x Hx. rewrite T20_lookup.
    destruct (Z.leb_spec (S + 5912) (bv_unsigned x)), (Z.ltb_spec (bv_unsigned x) (S + 5932)); cbn [andb].
    - apply Hfill. lia.
    - apply HagM. intros [Hq|Hq]; [cbn in Hq; lia | exact (Hx Hq)].
    - apply HagM. intros [Hq|Hq]; [cbn in Hq; lia | exact (Hx Hq)].
    - apply HagM. intros [Hq|Hq]; [cbn in Hq; lia | exact (Hx Hq)]. }
  assert (AGT0 : agree_out [(S + 5912, 20)] M (T20 M)).
  { intros x Hx. rewrite T20_lookup.
    destruct (Z.leb_spec (S + 5912) (bv_unsigned x)), (Z.ltb_spec (bv_unsigned x) (S + 5932)); cbn [andb];
      [exfalso; apply Hx; left; lia | reflexivity..]. }
  assert (STKT : StackA.stk_shz0 s6a_segs (T20 M) (sp - 16) Callee6a.AM_STK).
  { eapply (stk_shz0_agree s6a_segs [(S + 5912, 20)] M (T20 M)); [exact AGT0 | | exact STKM].
    apply DeflKitA6a.nogap_apart_shadow; [intros x [H|[]]; unfold SHB, HIGHMEM_LO; cbn in H; lia | unfold Callee6a.AM_STK; lia..]. }
  pose proof (DeflKitA6a.stk_out_tighten (T20 M) M1 (sp - 16) Callee6a.AM_STK AGT STKT HSTK1
                ltac:(unfold Callee6a.AM_STK; lia) ltac:(unfold Callee6a.AM_STK; lia) ltac:(lia)) as AGW.
  assert (HBT : BRm (T20 M) (set_matches (set_static_len (set_opt_len (ib_mid s) 0) 0) 0)).
  { unfold T20. apply (BR_st_matches _ _ _ _ F mem0 S p PBL HLb HFS).
    apply (BR_st_static_len _ _ _ _ F mem0 S p PBL HLb HFS). apply (BR_st_opt_len _ _ _ _ F mem0 S p PBL HLb HFS).
    exact HB. }
  assert (HB1 : BRm M1 (set_matches (set_static_len (set_opt_len (ib_mid s) 0) 0) 0)).
  { apply (BR_winA (T20 M) M1 _ [(sp - 16 - Callee6a.AM_STK, Callee6a.AM_STK)] HBT AGW).
    - intros x [H|[]]. apply HsubF. unfold Callee6a.AM_STK in H. lia.
    - apply disj_franges_cons; [unfold Callee6a.AM_STK, dsl_SIZE; lia | apply disj_franges_nil].
    - apply disj_franges_cons; [unfold Callee6a.AM_STK; lia | apply disj_franges_nil].
    - intros x Hx. rewrite T20_lookup in Hx.
      destruct (Z.leb_spec (S + 5912) (bv_unsigned x)), (Z.ltb_spec (bv_unsigned x) (S + 5932)); cbn [andb] in Hx;
        [rewrite (Hfill x) by lia; discriminate | apply HGR1; exact Hx..]. }
  (* the return: ra from the frame (memset's window is below it), sp back *)
  assert (Hra1 : rdn s6a_segs M1 (zw (sp - 16 + 8)) 8 = Some (Z_to_le_bytes 8 (bv_unsigned ra))).
  { replace (sp - 16 + 8) with (sp + -8) by lia. rewrite <- Hra.
    apply (rdn_agree_out s6a_segs _ M M1 (sp + -8) 8 HagM); [| lia | lia].
    apply disj_franges_cons; [lia|]. unfold StackA.stk_out.
    apply disj_franges_cons; [unfold Callee6a.AM_STK; lia|].
    apply disj_franges_cons; [|apply disj_franges_nil].
    unfold shadow_of, nshz, SHB, Callee6a.AM_STK, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia.
    change (2 ^ 3) with 8.
    assert (D0 : 0 <= (sp - 16 - 4096 + 4096 - 1) / 8 - (sp - 16 - 4096) / 8 + 1)
      by (pose proof (Z.div_le_mono (sp - 16 - 4096) (sp - 16 - 4096 + 4096 - 1) 8 ltac:(lia) ltac:(lia)); lia).
    rewrite Z2Nat.id by exact D0. change (2 ^ 47) with 140737488355328 in *. Z.div_mod_to_equations. lia. }
  assert (Q2 : getr R1 2 = zw (sp - 16)) by exact R2.
  assert (Q1 : getr R1 1 = zw (AddrA.f_init_block + 0x54c)) by (rewrite (Hfr1 1%bv) by reflexivity; exact P1).
  assert (EP : exists R,
            mstepsF s6a_segs RNG (mkst R1 ((waddr! (AddrA.f_init_block + 0x54c)) : word) M1 s6a_rom) (mkst R ra M1 s6a_rom)
            /\ getr R 2 = zw sp /\ getr R 1 = ra
            /\ (forall r : reg, reg_in r IB_CH = false -> getr R r = getr R1 r)).
  { pose proof (u64_range ra) as URA.
    run 3%nat (@nil bool) [RVal (EVar 36)] [(2, EVar 34)] [S; 0; sp - 16; 0; bv_unsigned ra].
    all: try lia.
    all: try (match goal with |- exists bs : list byte, _ =>
               exists (Z_to_le_bytes 8 (bv_unsigned ra)); split; [exact Hra1|];
               rewrite bytes_le_to_Z_of_Z; apply Z.mod_small; change (8 * Z.of_nat 8) with 64; lia end).
    lazymatch type of Hms with
    | mstepsF _ _ _ (mkst ?R ?pc ?M2 _) =>
        (* ret masks bit 0: ret_ok says that leaves ra *)
        assert (ER : zw (Z.land (bv_unsigned ra) (-2)) = ra)
          by (transitivity (v_jalr ra 0); [unfold v_jalr, jalr_tgtZ; rewrite Z.add_0_r; reflexivity | exact Hret]);
        exists R; split; [rewrite <- ER; exact Hms|];
        split; [lreg HR|]; split; [symex_reg HR (1%bv : reg) as A1; rewrite A1; first [reflexivity | apply zw_u] | fr_weak Hfr]
    end. }
  destruct EP as (R & Hms2 & Q2' & Q1' & HF2).
  exists R, M1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HB1|].
  split; [exact Q2'|]. split; [exact Q1'|]. split; [exact HSTK1|].
  intros r Hr. rewrite (HF2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

(* THE WALK: init_block from its entry to its return *)
Theorem init_block_runA : forall regs s,
  BRm mem s -> getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_init_block) : word) mem s6a_rom) (mkst R ra m' s6a_rom)
    /\ BRm m' (init_block s) /\ getr R 2 = zw sp
    /\ StackA.stk_shz0 s6a_segs m' (sp - 16) Callee6a.AM_STK
    /\ (forall r : reg, reg_in r TreesApiF6a.IB_CLOB6a = false -> getr R r = getr regs r).
Proof.
  intros regs s HB P10 P1 P2.
  pose proof HCF as (_ & _ & Hmapf & HdS & _).
  pose proof HSPH as HSPH'. unfold IB_FRAME6a, Callee6a.AM_STK, HIGHMEM_LO in HSPH'.
  destruct (ib_proA regs mem s HB (agree_out_refl _ _) HSB Hmapf P10 P1 P2)
    as (R1 & m1 & Hms1 & HB1 & Hag1 & HI1 & Hra1 & HF1).
  rewrite <- (TrSmall6u.zst_0 s TL) in HB1.
  destruct (zloopA 286 0 R1 m1 s ltac:(lia) ltac:(lia) HB1 Hag1 HI1) as (R2 & m2 & Hms2 & HB2 & Hag2 & HI2 & HS2 & HF2).
  cbn [Nat.add] in HB2.
  destruct (ib_unrollA R2 m2 _ HB2 Hag2 HI2)
    as (R3 & m3 & Hms3 & HB3 & Hag3 & Q10 & Q11 & Q12 & Q1 & Q2 & HS3 & HF3).
  assert (Hra3 : rdn s6a_segs m3 (zw (sp + -8)) 8 = Some (Z_to_le_bytes 8 (bv_unsigned ra))).
  { rewrite <- Hra1. apply (rdn_agree_out s6a_segs [(S, 5968)] m1 m3);
      [eapply agree_out_trans; [exact HS2 | exact HS3] | | cbn; lia | cbn; lia].
    apply disj_franges_cons; [unfold IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in HdS; lia | apply disj_franges_nil]. }
  destruct (ib_tailA R3 m3 _ HB3 Hag3 Hra3 Q10 Q11 Q12 Q1 Q2) as (R4 & m4 & Hms4 & HB4 & Q2' & Q1' & HST4 & HF4).
  exists R4, m4. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|]. exact Hms4. }
  split; [rewrite TrSmall6u.init_block_eq6u; exact HB4|]. split; [exact Q2'|]. split; [exact HST4|].
  (* ra comes back from the frame, sp is restored, every other register outside the clobbers is untouched *)
  reg_frame.
Qed.

End WalkIB.

(* THE CONTRACT (TreesApiF6a.init_block_run6aF) *)
Theorem init_block_run6aF_ok : TreesApiF6a.init_block_run6aF.
Proof.
  unfold TreesApiF6a.init_block_run6aF.
  intros RNG F mem0 mem S p PBL ds ra regs sp AMEMSET HLb HFS Hret HB HUB HSB HSS HAS HRWS HNI HCF HSPH HSP47
         HRT HMI HSTK P10 P1 P2 HRI HRF HRS HRSs HWSR.
  unfold A6A_INIT_BLOCK. replace (zw AddrA.f_init_block) with ((waddr! AddrA.f_init_block) : word) by (apply bv_eq; reflexivity).
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & HMS0 & _ & _).
  edestruct (init_block_runA F mem0 mem S p PBL ra sp RNG) with (regs := regs) (s := ds)
    as (R & m' & Hms & HB' & _ & HST & HFR); try eassumption.
  exists R, m'. split; [exact Hms|]. split; [exact HB'|]. split; [exact HST | exact HFR].
Qed.
End FXG.
