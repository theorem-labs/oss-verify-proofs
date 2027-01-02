(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate TrStored6a to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/TrStored6u.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require CalleeKits6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrStoredApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Lemma shz_rng_div : forall RNG P n, 0 <= P -> 0 < n -> rng RNG (shadow_of P) (Z.of_nat (nshz P n)) ->
  rng RNG (P / 2 ^ 3 + 2147450880) ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
Proof.
  intros RNG P n HP Hn H. unfold shadow_of, nshz, SHB in H. rewrite !Z.shiftr_div_pow2 in H by lia.
  rewrite Z2Nat.id in H by (Z.div_mod_to_equations; lia). exact H.
Qed.

Lemma wsr_div : forall RNG P n, 0 <= P -> 0 < n -> win_shad_rng RNG P n ->
  rng RNG (P / 2 ^ 3 + 2147450880) ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
Proof.
  intros RNG P n HP Hn H. unfold win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in H.
  rewrite !Z.shiftr_div_pow2 in H by (Z.div_mod_to_equations; lia).
  eapply rng_sub; [exact H | |]; Z.div_mod_to_equations; lia.
Qed.

Lemma wsr_sub : forall RNG P n P' n', win_shad_rng RNG P n -> 0 <= P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  win_shad_rng RNG P' n'.
Proof.
  intros RNG P n P' n' H H1 H2 H3. unfold win_shad_rng in *.
  assert (Hm : forall x y, 0 <= x <= y -> AsanEmbed.shad x <= AsanEmbed.shad y).
  { intros x y Hxy. unfold AsanEmbed.shad. rewrite !Z.shiftr_div_pow2 by lia.
    apply Z.add_le_mono_l, Z.div_le_mono; lia. }
  assert (A1 : 0 <= 64 * (P / 64) <= 64 * (P' / 64)).
  { split; [apply Z.mul_nonneg_nonneg; [lia | apply Z.div_pos; lia] | apply Z.mul_le_mono_nonneg_l; [lia | apply Z.div_le_mono; lia]]. }
  assert (A2 : 0 <= 64 * ((P' + n' + 63) / 64) <= 64 * ((P + n + 63) / 64)).
  { split; [apply Z.mul_nonneg_nonneg; [lia | apply Z.div_pos; lia] | apply Z.mul_le_mono_nonneg_l; [lia | apply Z.div_le_mono; lia]]. }
  pose proof (Hm _ _ A1) as M1. pose proof (Hm _ _ A2) as M2.
  eapply rng_sub; [exact H | lia | lia].
Qed.

Lemma sh_apart_divA : forall a n lo hi x, amem_rng a n -> amem_rng lo (hi - lo) -> a <= x < a + n ->
  x / 2 ^ 3 + 2147450881 <= lo \/ hi <= x / 2 ^ 3 + 2147450880.
Proof.
  intros a n lo hi x Ha Hb Hx. pose proof (shadow_apart_or a n lo (hi - lo) x Ha Hb Hx) as H.
  unfold shadow_of, SHB in H. rewrite Z.shiftr_div_pow2 in H by lia.
  first [ lia | (Z.div_mod_to_equations; lia) ].
Qed.
Lemma sh_acc_divA : forall P n X c, P <= X <= P + n - 1 ->
  P / 2 ^ 3 + c <= X / 2 ^ 3 + c /\
  X / 2 ^ 3 + c + Z.of_nat 1 <= P / 2 ^ 3 + c + ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
Proof.
  intros P n X c H.
  assert (A : P / 2 ^ 3 <= X / 2 ^ 3) by (apply Z.div_le_mono; lia).
  assert (B : X / 2 ^ 3 <= (P + n - 1) / 2 ^ 3) by (apply Z.div_le_mono; lia).
  first [ lia | (Z.div_mod_to_equations; lia) ].
Qed.
Lemma amem_bndA : forall a n, amem_rng a n -> 0 <= a /\ a + n <= 2 ^ 47.
Proof. intros a n H. unfold amem_rng, SHB, HIGHMEM_LO in H. lia. Qed.
Lemma amem_rng_subA : forall a n a' n', amem_rng a n -> a <= a' -> a' + n' <= a + n -> amem_rng a' n'.
Proof. intros a n a' n' H H1 H2. unfold amem_rng in *. lia. Qed.
Lemma sh_le64A : forall a n x, amem_rng a n -> a <= x < a + n -> x / 2 ^ 3 + 2147450880 <= 2 ^ 64.
Proof. intros a n x H Hx. unfold amem_rng, SHB, HIGHMEM_LO in H. Z.div_mod_to_equations; lia. Qed.

Section WalkSB.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation pend := (ds_pending ds).
Local Abbreviation bv := (ds_bi_valid ds).
Local Abbreviation bb := (ds_bi_buf ds).

Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis Hret : ret_ok ra.
Hypothesis HLb : BRH F S p PBL.

Hypothesis Hbu : sub_franges F (S + 5944) 4.
Hypothesis HBR0 : BR6a F mem0 S p PBL mem ds.
Hypothesis Hbinv : BINV PBL ds.
Hypothesis Hroom : ds_pending (tr_stored_block ds buf len last) <= PBL.
Hypothesis Hlast : 0 <= last <= 1.
Hypothesis Hlen : 0 <= len < 2 ^ 32.
Hypothesis HPBL : 0 < PBL.
Hypothesis HCF : call_frame F mem S PB PBL sp (SB_FRAME6a + AM_STK).
Hypothesis Hsrc : tsb_src6a F mem p ds buf bufp len.
Hypothesis HUB : UBT S p.
Hypothesis HRT : rt_cellsA mem.
Hypothesis HMI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs mem.
Hypothesis HSS : shz0 s6a_segs mem S dsl_SIZE.
Hypothesis HSP : shz0 s6a_segs mem PB PBL.
Hypothesis HAS : amem_rng S dsl_SIZE.
Hypothesis HAP : amem_rng PB PBL.
Hypothesis HWP : rwin mem PB PBL.
Hypothesis HSK : stk_shz0 s6a_segs mem (sp - SB_FRAME6a) AM_STK.
Hypothesis HHI : HIGHMEM_LO <= sp - SB_FRAME6a - AM_STK.
Hypothesis HSP47 : sp <= 2 ^ 47.
Hypothesis HRI : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo).
Hypothesis HRF : rng RNG (sp - SB_FRAME6a - AM_STK) (SB_FRAME6a + AM_STK).
Hypothesis HRS : rng RNG S dsl_SIZE.
Hypothesis HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)).
Hypothesis HRP : rng RNG PB PBL.
Hypothesis HRPs : win_shad_rng RNG PB PBL.
Hypothesis HRB : len <> 0 -> rng RNG bufp len /\ win_shad_rng RNG bufp len.

Lemma HRF' : rng RNG (sp - 4128) 4128.
Proof. pose proof Hlen as Hlen_arity; clear Hlen_arity.     replace (sp - 4128) with (sp - SB_FRAME6a - AM_STK) by (unfold SB_FRAME6a, AM_STK; lia). exact HRF. Qed.
Lemma HRS' : rng RNG S 5968.
Proof. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof Hlen as Hlen_arity; clear Hlen_arity.     pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply shz_rng_div; [lia | lia | exact HRSs]. Qed.
Lemma HRPd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof. pose proof Hlen as Hlen_arity; clear Hlen_arity.     pose proof HLb as (_ & HPB' & _). apply wsr_div; [lia | lia | exact HRPs]. Qed.

Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ?A \/ ?B => is_arithZ A; is_arithZ B
  | ~ ?A => is_arithZ A
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith := LiaFastL.prune_arith_ctx.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].

Local Ltac sh_acc_by :=
  first [ solve [rewrite ?(Z.mod_small _ (2 ^ 64)) by lia; apply sh_acc_divA; lia] | div_lia0 ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ HRPd); [reflexivity | lia | sh_acc_by]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ HRSd); [reflexivity | lia | sh_acc_by]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
      | context [p_pending_buf p] => acc_by HRP
      | context [S] => acc_by HRS'
      | _ => acc_by HRI
      end
  end.

Definition sCA : cfg :=
  CFG [] [] [EVar 37%nat] [(addr! (AddrAS.f__tr_stored_block + 0x350))] [].

Definition VBS : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 65536); (36%nat, 17); (37%nat, 2 ^ 64);
   (38%nat, 2 ^ 63); (39%nat, 2); (40%nat, 2 ^ 32); (41%nat, 2 ^ 64)].
Definition PINS : list (Z * expr) :=
  [(10, EVar 32); (11, EVar 41); (12, EVar 40); (13, EVar 39); (2, EVar 38); (1, EVar 37)].

Lemma HR1A : tsb_hP ds + 1 + 1 + 1 + 1 + len <= PBL.
Proof.
  pose proof Hroom as H. pose proof Hbinv as (Hbv & Hbb & _).
  rewrite tr_stored_block_eq, tsb_tail_pending in H by assumption. exact H.
Qed.

Local Ltac div_lia :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].

Local Ltac amem_byA :=
  lazymatch goal with
  | |- amem_rng ?t _ =>
      lazymatch t with
      | context [sp] => unfold amem_rng; right; unfold HIGHMEM_LO; split; lia
      | context [p_pending_buf p] => apply (amem_rng_subA PB PBL); [exact HAP | lia | lia]
      | context [S] => apply (amem_rng_subA S dsl_SIZE); [exact HAS | lia | unfold dsl_SIZE; lia]
      end
  end.
Local Ltac sh_sepA :=
  rewrite ?(Z.mod_small _ (2 ^ 64)) by lia;
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?x / 2 ^ 3 + 2147450880 =>
      lazymatch x with
      | context [p_pending_buf p] => apply (sh_apart_divA PB PBL lo hi x); [exact HAP | amem_byA | lia]
      | context [S] => apply (sh_apart_divA S dsl_SIZE lo hi x); [exact HAS | amem_byA | unfold dsl_SIZE; lia]
      end
  | |- ?x / 2 ^ 3 + 2147450880 <= 2 ^ 64 =>
      lazymatch x with
      | context [p_pending_buf p] => apply (sh_le64A PB PBL x); [exact HAP | lia]
      | context [S] => apply (sh_le64A S dsl_SIZE x); [exact HAS | unfold dsl_SIZE; lia]
      end
  end.
Local Ltac side_closer :=
  try solve [ assumption

            | lazymatch goal with
              | |- ex _ =>
                  first [ lazymatch goal with |- context [_ mod 2 ^ 64] => solve [rewrite Z.mod_small by lia; sh_rd] end
                        | solve [symex_read_auto] | solve [sh_rd] | solve [symex_store_auto] ]
              end

            | lazymatch goal with |- ex _ => fail | |- context [_ / 2 ^ 3] => first [ solve [sh_sepA] | div_lia ] end
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_store_auto
            | lazymatch goal with |- context [_ / 2 ^ 3] => fail | |- _ => div_lia end
            | symexF_acc ].

Local Definition tsb_hid (P : Prop) : Prop := P.
Local Ltac tsb_hide :=
  repeat match goal with
         | H : ?P |- _ =>
             lazymatch P with
             | tsb_hid _ => fail
             | context [_ \/ _] => change (tsb_hid P) in H
             end
         end.
Local Ltac tsb_unhide := unfold tsb_hid in *.
Local Ltac run fuel dirs rds :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in PINS in
  let vbv := eval vm_compute in VBS in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    tsb_hide; symexF s6a_segs sCA fuel dirs rdv pinsv vbv NoRegions
      [S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] NoVals F0 F0' RNG
      (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  try tsb_unhide;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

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
Local Ltac symexF_openK segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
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
                cbn [ed] in Hms; symex_pc_lit_in Hms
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
Local Ltac run_open fuel dirs rds :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in PINS in
  let vbv := eval vm_compute in VBS in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    tsb_hide; symexF_open s6a_segs sCA fuel dirs rdv pinsv vbv NoRegions
      [S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] NoVals F0 F0' RNG
      (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_openK fuel dirs rds :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in PINS in
  let vbv := eval vm_compute in VBS in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    tsb_hide; symexF_openK s6a_segs sCA fuel dirs rdv pinsv vbv NoRegions
      [S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] NoVals F0 F0' RNG
      (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac ob_side := try tsb_unhide; side_closer.

Local Ltac sc_open := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sc_close := lazymatch goal with |- context [_ / 2 ^ 3] => idtac | |- _ => symex_auto end.
Local Ltac rg_open :=
  cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn.
Local Ltac rg_rest :=
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.

Local Ltac open_sb :=
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD' & _); unfold dsl_SIZE in HS', HD';
  pose proof Hbinv as (Hbv & Hbb & Hpend);
  open_ubt HUB;
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb);
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP); unfold mapped, SB_FRAME6a, AM_STK in Hmapf, Hk, HsubF, HdS, HdP;
  unfold SB_FRAME6a, AM_STK, HIGHMEM_LO in HHI;
  pose proof HAS as HAS'; pose proof HAP as HAP'; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS', HAP';
  assert (HSS' : shz0 s6a_segs mem S 5968) by exact HSS;
  destruct (shbase_cells s6a_segs mem (proj1 HRT)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  assert (G1' : rdn s6a_segs mem (zw (0 + AddrAS.a__tr_stored_block_1)) 8
                = Some (Z_to_le_bytes 8 AddrAS.d___asan_shadow_memory_dynamic_address)) by exact G1;
  assert (G2' : rdn s6a_segs mem (zw (0 + AddrAS.d___asan_shadow_memory_dynamic_address)) 8
                = Some (Z_to_le_bytes 8 2147450880)) by exact G2;
  pose proof C40 as R40; pose proof C16 as R16; pose proof C5936 as R5936; pose proof C5940 as R5940;
  unfold cell in R40, R16, R5936, R5940; unfold dsl_SIZE in HdS;
  pose proof (u64_range ra) as U1.

Lemma E16A : 0 <= bv < 32 -> 0 <= bb < 2 ^ 16 ->
  (Z.lor (szwrap 16 bb) (zaluw ALU_SLL last bv)) mod 2 ^ 16 = sb_nb ds last.
Proof. pose proof Hlen as Hlen_arity; clear Hlen_arity.     intros H H'. unfold sb_nb. apply nb_eqm2; [exact H | rewrite szwrap_eqm by lia; apply Z.mod_small; exact H' | reflexivity]. Qed.

Lemma div_mod_byte1A : forall e, (e / 2 ^ 8) mod 2 ^ 8 = (e mod 2 ^ 16) / 2 ^ 8.
Proof. pose proof Hlen as Hlen_arity; clear Hlen_arity.
  intros e. rewrite <- !Z.shiftr_div_pow2, <- !Z.land_ones by lia.
  apply Z.bits_inj'; intros n Hn.
  rewrite Z.land_spec, Z.shiftr_spec, Z.shiftr_spec, Z.land_spec, !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 8), (Z.ltb_spec (n + 8) 16); try lia; reflexivity.
Qed.

Lemma byte1_eq6A : forall e nb, e mod 2 ^ 16 = nb -> wrap8 ((e / 2 ^ 8) mod 2 ^ 8) = wrap8 (Z.shiftr (wrap16 nb) 8).
Proof. pose proof Hlen as Hlen_arity; clear Hlen_arity.     intros e nb E. rewrite div_mod_byte1A. apply byte1_eq. exact E. Qed.

Lemma srl_eq_exactA : forall l b, 0 <= l < 2 -> 14 <= b <= 16 ->
  zaluw ALU_SRL l (0 - b + 16) mod 2 ^ 16 = Z.shiftr (wrap16 l) (Buf_size - b).
Proof. pose proof Hlen as Hlen_arity; clear Hlen_arity.
  intros l b Hl Hbv. rewrite zaluw_srl_small by lia. rewrite wrap16_mod', (Z.mod_small l) by lia.
  rewrite Z.shiftr_div_pow2 by (unfold Buf_size; lia). unfold Buf_size. replace (0 - b + 16) with (16 - b) by lia.
  assert (Hp : 1 <= 2 ^ (16 - b)) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
  assert (H0 : 0 <= l / 2 ^ (16 - b)) by (apply Z.div_pos; lia).
  assert (H1 : l / 2 ^ (16 - b) <= l) by (apply Z.div_le_upper_bound; [lia|]; nia).
  apply Z.mod_small. lia.
Qed.

Local Ltac bits8 :=
  rewrite ?wrap8_mod', ?wrap16_mod'; rewrite <- ?Z.shiftr_div_pow2 by lia; rewrite <- ?Z.land_ones by lia;
  change 65535 with (Z.ones 16);
  apply Z.bits_inj'; intros n Hn;
  repeat first [ rewrite Z.land_spec | rewrite Z.lxor_spec | rewrite Z.shiftr_spec by lia | rewrite Z.lnot_spec by lia
               | rewrite Z.testbit_ones_nonneg by lia ];
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b); try lia end;
  rewrite ?Bool.andb_true_r, ?Bool.andb_false_r, ?Bool.xorb_true_r, ?Bool.xorb_false_r; try reflexivity.

Lemma s6_b0A : forall l, wrap8 l = wrap8 (Z.land (wrap16 l) 255).
Proof. pose proof Hlen as Hlen_arity; clear Hlen_arity.     intros l. change 255 with (Z.ones 8). bits8. Qed.
Lemma s6_b1A : forall l, wrap8 (l / 2 ^ 8) = wrap8 (Z.shiftr (wrap16 (wrap16 l)) 8).
Proof. pose proof Hlen as Hlen_arity; clear Hlen_arity.     intros l. bits8. Qed.
Lemma s6_b2A : forall l, wrap8 (Z.lxor l 65535) = wrap8 (Z.land (wrap16 (Z.lnot l)) 255).
Proof. pose proof Hlen as Hlen_arity; clear Hlen_arity.     intros l. change 255 with (Z.ones 8). bits8. Qed.
Lemma s6_b3A : forall l, wrap8 (Z.lxor l 65535 / 2 ^ 8) = wrap8 (Z.shiftr (wrap16 (wrap16 (Z.lnot l))) 8).
Proof. pose proof Hlen as Hlen_arity; clear Hlen_arity.     intros l. bits8. Qed.

Lemma w8_mod16A : forall e, wrap8 (e mod 2 ^ 16) = wrap8 e.
Proof.
  intros e. rewrite !wrap8_mod'. apply Z.mod_mod_divide. exists (2 ^ 8). reflexivity.
Qed.

Lemma w8_land255A : forall b, wrap8 (Z.land b 255) = wrap8 b.
Proof. intros b. unfold wrap8. rewrite <- Z.land_assoc, Z.land_diag. reflexivity. Qed.

Lemma arr_set_congrA : forall (A A' : arr) (i i' v v' : Z),
  A = A' -> i = i' -> v = v' -> arr_set A i v = arr_set A' i' v'.
Proof. intros; subst; reflexivity. Qed.

Definition sb_s2 : deflate_state :=
  upd4 ds (tsb_lenA (tsb_hA ds last) (tsb_hP ds) len) (tsb_hP ds + 1 + 1 + 1 + 1) 0 0.

Definition FRMA (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  cell s6a_segs m (sp + -8) 8 (bv_unsigned ra) /\ cell s6a_segs m (sp + -16) 8 (bv_unsigned (getr regs 8))
  /\ cell s6a_segs m (sp + -24) 8 (bv_unsigned (getr regs 9)) /\ cell s6a_segs m (sp + -32) 8 (bv_unsigned (getr regs 18)).

Definition Fhd : franges := [(S + 40, 8); (S + 5936, 2); (S + 5940, 4); (PB, PBL); (sp - 32, 32); (S + 5944, 4)].

Definition hd_clob : list reg := [1; 2; 5; 6; 7; 8; 9; 10; 12; 13; 14; 15; 16; 17; 18; 28; 29; 30; 31]%bv.

Local Ltac br_fwdS HB M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes ?w ?v) =>
      br_fwdS HB M1;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          lazymatch a with
          | S + 40 => pose proof (BR_st_pending sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5936 => pose proof (BR_st_bi_buf sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5940 => pose proof (BR_st_bi_valid sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5944 => pose proof (BR_st_bi_used sg AL AD AB F mem0 S p PBL HL M1 s1 v Hbu H1) as H2
          | sp + _ =>
              pose proof (BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a (Z_to_le_bytes w v) H1
                            ltac:(lia) ltac:(rewrite length_Z_to_le_bytes; lia)
                            ltac:(rewrite length_Z_to_le_bytes; unfold dsl_SIZE in *; lia)
                            ltac:(rewrite length_Z_to_le_bytes; lia)
                            ltac:(rewrite length_Z_to_le_bytes; intros x Hx;
                                  match goal with Hs : sub_franges F _ (32 + 4096) |- _ => apply Hs end; lia)) as H2
          | _ =>
              let Hi := fresh in
              let ty := constr:(0 <= a - p_pending_buf p < PBL) in
              assert (Hi : ty) by lia;
              pose proof (BR_st_pb sg AL AD AB F mem0 S p PBL HL M1 s1 a (a - p_pending_buf p) v H1 ltac:(lia) Hi) as H2;
              clear Hi
          end;
          clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.

Lemma cell_write_same_atA : forall M a b (w : nat) v,
  b = a -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v)) a w v.
Proof. intros M a b w v -> Ha Hw. apply cell_write_same; assumption. Qed.

Local Ltac hide_nosp :=
  repeat match goal with
         | H : ?P |- _ =>
             lazymatch P with
             | tsb_hid _ => fail
             | context [_ \/ _] => lazymatch P with context [sp] => fail | _ => change (tsb_hid P) in H end
             end
         end.
Local Ltac lia_fr := first [ solve [tsb_hide; lia] | solve [hide_nosp; lia] | lia ].
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_atA; [lia_fr | lia_fr | cbn; lia_fr]
                | apply cell_write_other;
                  [ | lia_fr | cbn; lia_fr | lia_fr
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia_fr
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia_fr ] ]);
  try assumption.

Local Ltac fhd_pick :=
  lazymatch goal with
  | |- sub_franges _ (S + 40) _ => idtac
  | |- sub_franges _ (S + 5936) _ => apply sub_franges_later
  | |- sub_franges _ (S + 5940) _ => do 2 apply sub_franges_later
  | |- sub_franges _ (S + 5944) _ => do 5 apply sub_franges_later
  | |- sub_franges _ ?a _ =>
      lazymatch a with
      | context [sp] => do 4 apply sub_franges_later
      | context [p_pending_buf p] => do 3 apply sub_franges_later
      end
  end;
  apply sub_franges_here; cbn; lia_fr.
Local Ltac agree_chain :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | rewrite ?length_Z_to_le_bytes; unfold Fhd;
            first [ solve [fhd_pick] | repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ] ] ]);
  apply agree_out_refl.

Local Ltac reg_goal HR Hfr :=
  first [ lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end; assumption
        | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
          rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia | assumption] ].

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac is_keep_ac T := first [ is_arithZ T | lazymatch T with cell _ _ _ _ _ => idtac end ].
Local Ltac keep_ac :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_keep_ac T then fail else clear H
         end.
Local Ltac frame_cells_fast := first [ solve [ keep_ac; frame_cells ] | frame_cells ].
Local Ltac hd_fin :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    br_fwdS HBR0 M;
    lazymatch goal with HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
      exists R, M; split; [exact Hms|];
      split;
      [ refine (BR_eqst _ _ _ _ _ _ _ _ _ M s1 _ HB _)
      | split; [clear HR Hfr HB Hms; repeat match goal with H : inv_ok _ _ _ _ |- _ => clear H end;
                pose proof (amem_bndA _ _ HAS) as BSa; pose proof (amem_bndA _ _ HAP) as BPa; unfold FRMA; repeat match goal with |- _ /\ _ => split end; frame_cells_fast|];
        split; [clear HR Hfr HB Hms; repeat match goal with H : inv_ok _ _ _ _ |- _ => clear H end;
                pose proof (amem_bndA _ _ HAS) as BSa; pose proof (amem_bndA _ _ HAP) as BPa; agree_chain|];
        split; [intros x Hx; repeat apply wbytes_grows; exact Hx|];
        split; [reg_goal HR Hfr|]; split; [reg_goal HR Hfr|]; split; [reg_goal HR Hfr|]; split; [reg_goal HR Hfr|];
        split; [reg_goal HR Hfr|]; split; [reg_goal HR Hfr|]; split; [reg_goal HR Hfr | fr_weak Hfr] ]
    end
  end.

Local Ltac hd_open :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    br_fwdS HBR0 M;
    lazymatch goal with HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
      exists R, M; split; [exact Hms|];
      split;
      [ refine (BR_eqst _ _ _ _ _ _ _ _ _ M s1 _ HB _)
      | repeat match goal with |- _ /\ _ => split end ]
    end
  end.
Local Ltac hd_clear :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst _ _ ?M _) |- _ =>
    lazymatch goal with HB : BR _ _ _ _ _ _ _ _ _ M _ |- _ => clear HR Hfr HB Hms end
  end;
  repeat match goal with H : inv_ok _ _ _ _ |- _ => clear H end;
  pose proof (amem_bndA _ _ HAS) as BSa; pose proof (amem_bndA _ _ HAP) as BPa.
Local Ltac hd_frame := hd_clear; unfold FRMA; repeat match goal with |- _ /\ _ => split end; frame_cells_fast.
Local Ltac hd_agree := hd_clear; agree_chain.
Local Ltac hd_grow := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; repeat apply wbytes_grows; exact Hx.
Local Ltac hd_reg := lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ => reg_goal HR Hfr end.
Local Ltac hd_fr := lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ => fr_weak Hfr end.

Definition RDA : list (option expr) :=
  [RVal (ELit AddrAS.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0); RVal (EVar 35);
   RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (EVar 33); RVal (ELit 0);
   RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)].
Definition RDB : list (option expr) :=
  [RVal (ELit AddrAS.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0); RVal (EVar 35);
   RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (EVar 33); RVal (ELit 0); RVal (ELit 0);
   RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)].
Definition RDC : list (option expr) :=
  [RVal (ELit AddrAS.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0); RVal (EVar 35);
   RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (EVar 33); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
   RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)].

Definition DRA : list bool :=
  [false; true; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false;
   false; false].

Definition DRB : list bool :=
  [false; true; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false;
   false; false].

Definition DRC : list bool :=
  [false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false;
   false; false; false; false; false; false; false].
Definition HDA1_RUN := ltac:(
  let pins := eval vm_compute in PINS in
  let vb := eval vm_compute in VBS in
  let rdv := eval vm_compute in RDA in
  let pcw := constr:(((waddr! AddrAS.f__tr_stored_block) : word)) in
  let pcz := lazymatch pcw with
             | zw ?z => z | Z_to_bv 64 ?z => z
             | _ => StepTac.vm_eval (bv_unsigned pcw) end in
  let sok := symex_decl2 s6a_segs sCA 200%nat DRA rdv pins vb NoRegions 10%nat pcz in
  let r := eval vm_compute in (run s6a_segs sCA 200%nat true DRA rdv (entry_state pcz pins vb 10%nat sok) []) in
  exact r).
Lemma post_hdA_1 : forall regs R,
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw sp -> getr regs 1 = ra -> bv <= 5 ->
  regs_ok (mkE regs ([S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] ++ NoVals) F0 F0') (s_regs (fst HDA1_RUN)) R ->
  (forall r : reg, reg_in r (changed (sr_pins PINS sr_id) (s_regs (fst HDA1_RUN))) = false -> getr R r = getr regs r) ->
  mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f__tr_stored_block) : word) mem s6a_rom)
    (mkst R ((waddr! (AddrAS.f__tr_stored_block + 0x350)) : word) (mem_denot (mkE regs ([S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] ++ NoVals) F0 F0') mem (s_log (fst HDA1_RUN))) s6a_rom) ->
  exists R M, mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f__tr_stored_block) : word) mem s6a_rom)
                (mkst R ((waddr! (AddrAS.f__tr_stored_block + 0x350)) : word) M s6a_rom)
    /\ BR6a F mem0 S p PBL M sb_s2 /\ FRMA regs M /\ agree_out Fhd mem M
    /\ (forall x, mem x <> None -> M x <> None)
    /\ getr R 2 = zw (sp + -32) /\ getr R 8 = zw len /\ getr R 9 = zw (S + 40)
    /\ getr R 18 = zw ((S + 40) / 2 ^ 3 + 2147450880) /\ getr R 10 = zw (S + 16)
    /\ getr R 13 = zw ((S + 16) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw bufp
    /\ (forall r : reg, reg_in r hd_clob = false -> getr R r = getr regs r).
Proof.
  intros regs R P10 P11 P12 P13 P2 P1 CA HR Hfr Hms. open_sb.
  assert (P11' : getr regs 11 = zw (bv_unsigned (getr regs 11))) by (symmetry; apply zw_u).
  pose proof (u64_range (getr regs 11)) as U11.
  assert (P1' : getr regs 1 = zw (bv_unsigned ra)) by (rewrite P1; symmetry; apply zw_u).
  pose proof HR1A as HRm. pose proof (sb_nb_range ds last) as Hnb.
  pose proof (E16A ltac:(lia) ltac:(lia)) as E.
  unfold sb_s2.
    replace (tsb_hP ds) with (pend + 1) in * by (unfold tsb_hP; destruct (Z.leb_spec bv 5); lia).
    replace (tsb_hA ds last) with (arr_set (ds_pending_buf ds) pend (wrap8 (sb_nb ds last)))
      by (unfold tsb_hA; destruct (Z.leb_spec bv 5); [reflexivity | lia]).
  let ch := eval vm_compute in (changed (sr_pins PINS sr_id) (s_regs (fst HDA1_RUN))) in
  change (changed (sr_pins PINS sr_id) (s_regs (fst HDA1_RUN))) with ch in Hfr.
  unfold HDA1_RUN in HR, Hms. cbn [fst s_regs s_pc s_log] in HR, Hms. symex_cbn_in Hms.
    hd_open. 12: hd_fr. 5-11: hd_reg. 4: hd_grow. 3: hd_agree. 2: (hd_clear; unfold FRMA; repeat match goal with |- _ /\ _ => split end).
    5: frame_cells_fast. 4: frame_cells_fast. 3: frame_cells_fast. 2: frame_cells_fast.
    st_eq; [| lia | reflexivity | reflexivity].
    unfold tsb_lenA. repeat (apply arr_set_congrA; [ | lia | ]); [reflexivity | ..].
    all: first [ rewrite w8_mod16A, <- E, w8_mod16A; reflexivity | apply s6_b0A | apply s6_b1A | apply s6_b2A
               | apply s6_b3A ].
Qed.
Lemma sc_hdA_1 : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw sp -> getr regs 1 = ra -> bv <= 5 ->
  scs_denot s6a_segs mem (mkE regs ([S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] ++ NoVals) F0 F0') (rev (snd HDA1_RUN)).
Proof.
  intros regs P10 P11 P12 P13 P2 P1 CA. open_sb.
  assert (P11' : getr regs 11 = zw (bv_unsigned (getr regs 11))) by (symmetry; apply zw_u).
  pose proof (u64_range (getr regs 11)) as U11.
  assert (P1' : getr regs 1 = zw (bv_unsigned ra)) by (rewrite P1; symmetry; apply zw_u).
  pose proof HR1A as HRm. pose proof (sb_nb_range ds last) as Hnb.
  pose proof (E16A ltac:(lia) ltac:(lia)) as E.
    replace (tsb_hP ds) with (pend + 1) in * |- by (unfold tsb_hP; destruct (Z.leb_spec bv 5); lia).
  tsb_hide.
  let s := eval vm_compute in (rev (snd HDA1_RUN)) in
  change (scs_denot s6a_segs mem (mkE regs ([S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] ++ NoVals) F0 F0') (rev (snd HDA1_RUN))) with (scs_denot s6a_segs mem (mkE regs ([S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] ++ NoVals) F0 F0') s).
    sc_open.
    58-67: (sc_close; ob_side).
    48-57: (sc_close; ob_side).
    45-47: (sc_close; ob_side).
    35-44: (sc_close; ob_side).
    25-34: (sc_close; ob_side).
    23-24: (sc_close; ob_side).
    13-22: (sc_close; ob_side).
    3-12: (sc_close; ob_side).
    1-2: (sc_close; ob_side).
    all: try tsb_unhide.
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [side_closer] end).
Qed.

Lemma hdA_1 : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw sp -> getr regs 1 = ra -> bv <= 5 ->
  exists R M, mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f__tr_stored_block) : word) mem s6a_rom)
                (mkst R ((waddr! (AddrAS.f__tr_stored_block + 0x350)) : word) M s6a_rom)
    /\ BR6a F mem0 S p PBL M sb_s2 /\ FRMA regs M /\ agree_out Fhd mem M
    /\ (forall x, mem x <> None -> M x <> None)
    /\ getr R 2 = zw (sp + -32) /\ getr R 8 = zw len /\ getr R 9 = zw (S + 40)
    /\ getr R 18 = zw ((S + 40) / 2 ^ 3 + 2147450880) /\ getr R 10 = zw (S + 16)
    /\ getr R 13 = zw ((S + 16) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw bufp
    /\ (forall r : reg, reg_in r hd_clob = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P11 P12 P13 P2 P1. open_sb.
  assert (P11' : getr regs 11 = zw (bv_unsigned (getr regs 11))) by (symmetry; apply zw_u).
  pose proof (u64_range (getr regs 11)) as U11.
  assert (P1' : getr regs 1 = zw (bv_unsigned ra)) by (rewrite P1; symmetry; apply zw_u).
  pose proof HR1A as HRm. pose proof (sb_nb_range ds last) as Hnb.
  pose proof (E16A ltac:(lia) ltac:(lia)) as E.
  unfold sb_s2.
  intros CA.

    replace (tsb_hP ds) with (pend + 1) in * |- by (unfold tsb_hP; destruct (Z.leb_spec bv 5); lia).
    run_openK 200%nat DRA RDA.
    6: (ob_acc; ob_side).
    5: rg_open.
    29-31: (rg_rest; ob_side).
    26-28: (rg_rest; ob_side).
    23-25: (rg_rest; ob_side).
    20-22: (rg_rest; ob_side).
    19: (rg_rest; ob_side).
    16-18: (rg_rest; ob_side).
    13-15: (rg_rest; ob_side).
    12: (rg_rest; ob_side).
    9-11: (rg_rest; ob_side).
    6-8: (rg_rest; ob_side).
    5: (rg_rest; ob_side).
    4: (ob_fb; ob_side). 3: (ob_vb; ob_side). 2: (ob_pins; ob_side).
    1: exact (sc_hdA_1 regs P10 P11 P12 P13 P2 P1 CA).
    all: try tsb_unhide.
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [side_closer] end).
    lazymatch goal with HR : regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      exact (post_hdA_1 regs R P10 P11 P12 P13 P2 P1 CA HR Hfr Hms)
    end.
Qed.
Definition HDA2_RUN := ltac:(
  let pins := eval vm_compute in PINS in
  let vb := eval vm_compute in VBS in
  let rdv := eval vm_compute in RDB in
  let pcw := constr:(((waddr! AddrAS.f__tr_stored_block) : word)) in
  let pcz := lazymatch pcw with
             | zw ?z => z | Z_to_bv 64 ?z => z
             | _ => StepTac.vm_eval (bv_unsigned pcw) end in
  let sok := symex_decl2 s6a_segs sCA 200%nat DRB rdv pins vb NoRegions 10%nat pcz in
  let r := eval vm_compute in (run s6a_segs sCA 200%nat true DRB rdv (entry_state pcz pins vb 10%nat sok) []) in
  exact r).
Lemma post_hdA_2 : forall regs R,
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw sp -> getr regs 1 = ra -> 5 < bv -> bv <= 13 ->
  regs_ok (mkE regs ([S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] ++ NoVals) F0 F0') (s_regs (fst HDA2_RUN)) R ->
  (forall r : reg, reg_in r (changed (sr_pins PINS sr_id) (s_regs (fst HDA2_RUN))) = false -> getr R r = getr regs r) ->
  mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f__tr_stored_block) : word) mem s6a_rom)
    (mkst R ((waddr! (AddrAS.f__tr_stored_block + 0x350)) : word) (mem_denot (mkE regs ([S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] ++ NoVals) F0 F0') mem (s_log (fst HDA2_RUN))) s6a_rom) ->
  exists R M, mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f__tr_stored_block) : word) mem s6a_rom)
                (mkst R ((waddr! (AddrAS.f__tr_stored_block + 0x350)) : word) M s6a_rom)
    /\ BR6a F mem0 S p PBL M sb_s2 /\ FRMA regs M /\ agree_out Fhd mem M
    /\ (forall x, mem x <> None -> M x <> None)
    /\ getr R 2 = zw (sp + -32) /\ getr R 8 = zw len /\ getr R 9 = zw (S + 40)
    /\ getr R 18 = zw ((S + 40) / 2 ^ 3 + 2147450880) /\ getr R 10 = zw (S + 16)
    /\ getr R 13 = zw ((S + 16) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw bufp
    /\ (forall r : reg, reg_in r hd_clob = false -> getr R r = getr regs r).
Proof.
  intros regs R P10 P11 P12 P13 P2 P1 CA CB HR Hfr Hms. open_sb.
  assert (P11' : getr regs 11 = zw (bv_unsigned (getr regs 11))) by (symmetry; apply zw_u).
  pose proof (u64_range (getr regs 11)) as U11.
  assert (P1' : getr regs 1 = zw (bv_unsigned ra)) by (rewrite P1; symmetry; apply zw_u).
  pose proof HR1A as HRm. pose proof (sb_nb_range ds last) as Hnb.
  pose proof (E16A ltac:(lia) ltac:(lia)) as E.
  unfold sb_s2.
    replace (tsb_hP ds) with (pend + 1 + 1) in * by (unfold tsb_hP; destruct (Z.leb_spec bv 5); [lia|];
                                                    destruct (Z.leb_spec bv 13); lia).
    replace (tsb_hA ds last) with (arr_set (arr_set (ds_pending_buf ds) pend (wrap8 (Z.land (sb_nb ds last) 255)))
                                     (pend + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb ds last)) 8)))
      by (unfold tsb_hA; destruct (Z.leb_spec bv 5); [lia|]; destruct (Z.leb_spec bv 13); [reflexivity | lia]).
  let ch := eval vm_compute in (changed (sr_pins PINS sr_id) (s_regs (fst HDA2_RUN))) in
  change (changed (sr_pins PINS sr_id) (s_regs (fst HDA2_RUN))) with ch in Hfr.
  unfold HDA2_RUN in HR, Hms. cbn [fst s_regs s_pc s_log] in HR, Hms. symex_cbn_in Hms.
    hd_open. 12: hd_fr. 5-11: hd_reg. 4: hd_grow. 3: hd_agree. 2: (hd_clear; unfold FRMA; repeat match goal with |- _ /\ _ => split end).
    5: frame_cells_fast. 4: frame_cells_fast. 3: frame_cells_fast. 2: frame_cells_fast.
    st_eq; [| lia | reflexivity | reflexivity].
    unfold tsb_lenA. repeat (apply arr_set_congrA; [ | lia | ]); [reflexivity | ..].
    all: first [ rewrite w8_land255A, <- E, w8_mod16A; reflexivity | apply byte1_eq6A; exact E
               | apply s6_b0A | apply s6_b1A | apply s6_b2A | apply s6_b3A ].
Qed.
Lemma sc_hdA_2 : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw sp -> getr regs 1 = ra -> 5 < bv -> bv <= 13 ->
  scs_denot s6a_segs mem (mkE regs ([S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] ++ NoVals) F0 F0') (rev (snd HDA2_RUN)).
Proof.
  intros regs P10 P11 P12 P13 P2 P1 CA CB. open_sb.
  assert (P11' : getr regs 11 = zw (bv_unsigned (getr regs 11))) by (symmetry; apply zw_u).
  pose proof (u64_range (getr regs 11)) as U11.
  assert (P1' : getr regs 1 = zw (bv_unsigned ra)) by (rewrite P1; symmetry; apply zw_u).
  pose proof HR1A as HRm. pose proof (sb_nb_range ds last) as Hnb.
  pose proof (E16A ltac:(lia) ltac:(lia)) as E.
    replace (tsb_hP ds) with (pend + 1 + 1) in * |- by (unfold tsb_hP; destruct (Z.leb_spec bv 5); [lia|];
                                                    destruct (Z.leb_spec bv 13); lia).
  tsb_hide.
  let s := eval vm_compute in (rev (snd HDA2_RUN)) in
  change (scs_denot s6a_segs mem (mkE regs ([S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] ++ NoVals) F0 F0') (rev (snd HDA2_RUN))) with (scs_denot s6a_segs mem (mkE regs ([S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] ++ NoVals) F0 F0') s).
    sc_open.
    62-71: (sc_close; ob_side).
    52-61: (sc_close; ob_side).
    49-51: (sc_close; ob_side).
    39-48: (sc_close; ob_side).
    29-38: (sc_close; ob_side).
    25-28: (sc_close; ob_side).
    15-24: (sc_close; ob_side).
    5-14: (sc_close; ob_side).
    1-4: (sc_close; ob_side).
    all: try tsb_unhide.
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [side_closer] end).
Qed.

Lemma hdA_2 : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw sp -> getr regs 1 = ra -> 5 < bv -> bv <= 13 ->
  exists R M, mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f__tr_stored_block) : word) mem s6a_rom)
                (mkst R ((waddr! (AddrAS.f__tr_stored_block + 0x350)) : word) M s6a_rom)
    /\ BR6a F mem0 S p PBL M sb_s2 /\ FRMA regs M /\ agree_out Fhd mem M
    /\ (forall x, mem x <> None -> M x <> None)
    /\ getr R 2 = zw (sp + -32) /\ getr R 8 = zw len /\ getr R 9 = zw (S + 40)
    /\ getr R 18 = zw ((S + 40) / 2 ^ 3 + 2147450880) /\ getr R 10 = zw (S + 16)
    /\ getr R 13 = zw ((S + 16) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw bufp
    /\ (forall r : reg, reg_in r hd_clob = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P11 P12 P13 P2 P1. open_sb.
  assert (P11' : getr regs 11 = zw (bv_unsigned (getr regs 11))) by (symmetry; apply zw_u).
  pose proof (u64_range (getr regs 11)) as U11.
  assert (P1' : getr regs 1 = zw (bv_unsigned ra)) by (rewrite P1; symmetry; apply zw_u).
  pose proof HR1A as HRm. pose proof (sb_nb_range ds last) as Hnb.
  pose proof (E16A ltac:(lia) ltac:(lia)) as E.
  unfold sb_s2.
  intros CA CB.

    replace (tsb_hP ds) with (pend + 1 + 1) in * |- by (unfold tsb_hP; destruct (Z.leb_spec bv 5); [lia|];
                                                    destruct (Z.leb_spec bv 13); lia).
    run_openK 200%nat DRB RDB.
    6: (ob_acc; ob_side).
    5: rg_open.
    31-33: (rg_rest; ob_side).
    28-30: (rg_rest; ob_side).
    25-27: (rg_rest; ob_side).
    22-24: (rg_rest; ob_side).
    20-21: (rg_rest; ob_side).
    17-19: (rg_rest; ob_side).
    14-16: (rg_rest; ob_side).
    12-13: (rg_rest; ob_side).
    9-11: (rg_rest; ob_side).
    6-8: (rg_rest; ob_side).
    5: (rg_rest; ob_side).
    4: (ob_fb; ob_side). 3: (ob_vb; ob_side). 2: (ob_pins; ob_side).
    1: exact (sc_hdA_2 regs P10 P11 P12 P13 P2 P1 CA CB).
    all: try tsb_unhide.
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [side_closer] end).
    lazymatch goal with HR : regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      exact (post_hdA_2 regs R P10 P11 P12 P13 P2 P1 CA CB HR Hfr Hms)
    end.
Qed.
Definition HDA3_RUN := ltac:(
  let pins := eval vm_compute in PINS in
  let vb := eval vm_compute in VBS in
  let rdv := eval vm_compute in RDC in
  let pcw := constr:(((waddr! AddrAS.f__tr_stored_block) : word)) in
  let pcz := lazymatch pcw with
             | zw ?z => z | Z_to_bv 64 ?z => z
             | _ => StepTac.vm_eval (bv_unsigned pcw) end in
  let sok := symex_decl2 s6a_segs sCA 200%nat DRC rdv pins vb NoRegions 10%nat pcz in
  let r := eval vm_compute in (run s6a_segs sCA 200%nat true DRC rdv (entry_state pcz pins vb 10%nat sok) []) in
  exact r).
Lemma post_hdA_3 : forall regs R,
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw sp -> getr regs 1 = ra -> 5 < bv -> 13 < bv ->
  regs_ok (mkE regs ([S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] ++ NoVals) F0 F0') (s_regs (fst HDA3_RUN)) R ->
  (forall r : reg, reg_in r (changed (sr_pins PINS sr_id) (s_regs (fst HDA3_RUN))) = false -> getr R r = getr regs r) ->
  mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f__tr_stored_block) : word) mem s6a_rom)
    (mkst R ((waddr! (AddrAS.f__tr_stored_block + 0x350)) : word) (mem_denot (mkE regs ([S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] ++ NoVals) F0 F0') mem (s_log (fst HDA3_RUN))) s6a_rom) ->
  exists R M, mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f__tr_stored_block) : word) mem s6a_rom)
                (mkst R ((waddr! (AddrAS.f__tr_stored_block + 0x350)) : word) M s6a_rom)
    /\ BR6a F mem0 S p PBL M sb_s2 /\ FRMA regs M /\ agree_out Fhd mem M
    /\ (forall x, mem x <> None -> M x <> None)
    /\ getr R 2 = zw (sp + -32) /\ getr R 8 = zw len /\ getr R 9 = zw (S + 40)
    /\ getr R 18 = zw ((S + 40) / 2 ^ 3 + 2147450880) /\ getr R 10 = zw (S + 16)
    /\ getr R 13 = zw ((S + 16) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw bufp
    /\ (forall r : reg, reg_in r hd_clob = false -> getr R r = getr regs r).
Proof.
  intros regs R P10 P11 P12 P13 P2 P1 CA CB HR Hfr Hms. open_sb.
  assert (P11' : getr regs 11 = zw (bv_unsigned (getr regs 11))) by (symmetry; apply zw_u).
  pose proof (u64_range (getr regs 11)) as U11.
  assert (P1' : getr regs 1 = zw (bv_unsigned ra)) by (rewrite P1; symmetry; apply zw_u).
  pose proof HR1A as HRm. pose proof (sb_nb_range ds last) as Hnb.
  pose proof (E16A ltac:(lia) ltac:(lia)) as E.
  unfold sb_s2.
    replace (tsb_hP ds) with (pend + 1 + 1 + 1) in * by (unfold tsb_hP; destruct (Z.leb_spec bv 5); [lia|];
                                                        destruct (Z.leb_spec bv 13); lia).
    replace (tsb_hA ds last) with
      (arr_set (arr_set (arr_set (ds_pending_buf ds) pend (wrap8 (Z.land (sb_nb ds last) 255)))
                        (pend + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb ds last)) 8)))
               (pend + 1 + 1) (wrap8 (Z.shiftr (wrap16 last) (Buf_size - bv))))
      by (unfold tsb_hA; destruct (Z.leb_spec bv 5); [lia|]; destruct (Z.leb_spec bv 13); [lia | reflexivity]).
  let ch := eval vm_compute in (changed (sr_pins PINS sr_id) (s_regs (fst HDA3_RUN))) in
  change (changed (sr_pins PINS sr_id) (s_regs (fst HDA3_RUN))) with ch in Hfr.
  unfold HDA3_RUN in HR, Hms. cbn [fst s_regs s_pc s_log] in HR, Hms. symex_cbn_in Hms.
    hd_open. 12: hd_fr. 5-11: hd_reg. 4: hd_grow. 3: hd_agree. 2: (hd_clear; unfold FRMA; repeat match goal with |- _ /\ _ => split end).
    5: frame_cells_fast. 4: frame_cells_fast. 3: frame_cells_fast. 2: frame_cells_fast.
    st_eq; [| lia | reflexivity | reflexivity].
    unfold tsb_lenA. repeat (apply arr_set_congrA; [ | lia | ]); [reflexivity | ..].
    all: first [ exact (byte0_eq _ _ E) | apply byte1_eq6A; exact E
               | rewrite szwrap32_small by lia; rewrite srl_eq_exactA by lia; reflexivity
               | rewrite srl_eq_exactA by lia; reflexivity
               | apply s6_b0A | apply s6_b1A | apply s6_b2A | apply s6_b3A ].
Qed.
Lemma sc_hdA_3 : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw sp -> getr regs 1 = ra -> 5 < bv -> 13 < bv ->
  scs_denot s6a_segs mem (mkE regs ([S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] ++ NoVals) F0 F0') (rev (snd HDA3_RUN)).
Proof.
  intros regs P10 P11 P12 P13 P2 P1 CA CB. open_sb.
  assert (P11' : getr regs 11 = zw (bv_unsigned (getr regs 11))) by (symmetry; apply zw_u).
  pose proof (u64_range (getr regs 11)) as U11.
  assert (P1' : getr regs 1 = zw (bv_unsigned ra)) by (rewrite P1; symmetry; apply zw_u).
  pose proof HR1A as HRm. pose proof (sb_nb_range ds last) as Hnb.
  pose proof (E16A ltac:(lia) ltac:(lia)) as E.
    replace (tsb_hP ds) with (pend + 1 + 1 + 1) in * |- by (unfold tsb_hP; destruct (Z.leb_spec bv 5); [lia|];
                                                        destruct (Z.leb_spec bv 13); lia).
  tsb_hide.
  let s := eval vm_compute in (rev (snd HDA3_RUN)) in
  change (scs_denot s6a_segs mem (mkE regs ([S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] ++ NoVals) F0 F0') (rev (snd HDA3_RUN))) with (scs_denot s6a_segs mem (mkE regs ([S; PB; pend; bb; bv; bv_unsigned ra; sp; last; len; bv_unsigned (getr regs 11)] ++ NoVals) F0 F0') s).
    sc_open.
    71-80: (sc_close; ob_side).
    61-70: (sc_close; ob_side).
    55-60: (sc_close; ob_side).
    45-54: (sc_close; ob_side).
    35-44: (sc_close; ob_side).
    28-34: (sc_close; ob_side).
    18-27: (sc_close; ob_side).
    8-17: (sc_close; ob_side).
    1-7: (sc_close; ob_side).
    all: try tsb_unhide.
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [side_closer] end).
Qed.

Lemma hdA_3 : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw sp -> getr regs 1 = ra -> 5 < bv -> 13 < bv ->
  exists R M, mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f__tr_stored_block) : word) mem s6a_rom)
                (mkst R ((waddr! (AddrAS.f__tr_stored_block + 0x350)) : word) M s6a_rom)
    /\ BR6a F mem0 S p PBL M sb_s2 /\ FRMA regs M /\ agree_out Fhd mem M
    /\ (forall x, mem x <> None -> M x <> None)
    /\ getr R 2 = zw (sp + -32) /\ getr R 8 = zw len /\ getr R 9 = zw (S + 40)
    /\ getr R 18 = zw ((S + 40) / 2 ^ 3 + 2147450880) /\ getr R 10 = zw (S + 16)
    /\ getr R 13 = zw ((S + 16) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw bufp
    /\ (forall r : reg, reg_in r hd_clob = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P11 P12 P13 P2 P1. open_sb.
  assert (P11' : getr regs 11 = zw (bv_unsigned (getr regs 11))) by (symmetry; apply zw_u).
  pose proof (u64_range (getr regs 11)) as U11.
  assert (P1' : getr regs 1 = zw (bv_unsigned ra)) by (rewrite P1; symmetry; apply zw_u).
  pose proof HR1A as HRm. pose proof (sb_nb_range ds last) as Hnb.
  pose proof (E16A ltac:(lia) ltac:(lia)) as E.
  unfold sb_s2.
  intros CA CB.

    replace (tsb_hP ds) with (pend + 1 + 1 + 1) in * |- by (unfold tsb_hP; destruct (Z.leb_spec bv 5); [lia|];
                                                        destruct (Z.leb_spec bv 13); lia).
    run_openK 200%nat DRC RDC.
    6: (ob_acc; ob_side).
    5: rg_open.
    33-35: (rg_rest; ob_side).
    30-32: (rg_rest; ob_side).
    27-29: (rg_rest; ob_side).
    24-26: (rg_rest; ob_side).
    21-23: (rg_rest; ob_side).
    18-20: (rg_rest; ob_side).
    15-17: (rg_rest; ob_side).
    12-14: (rg_rest; ob_side).
    9-11: (rg_rest; ob_side).
    6-8: (rg_rest; ob_side).
    5: (rg_rest; ob_side).
    4: (ob_fb; ob_side). 3: (ob_vb; ob_side). 2: (ob_pins; ob_side).
    1: exact (sc_hdA_3 regs P10 P11 P12 P13 P2 P1 CA CB).
    all: try tsb_unhide.
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- _ => solve [side_closer] end).
    lazymatch goal with HR : regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      exact (post_hdA_3 regs R P10 P11 P12 P13 P2 P1 CA CB HR Hfr Hms)
    end.
Qed.

Lemma hdA : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M, mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f__tr_stored_block) : word) mem s6a_rom)
                (mkst R ((waddr! (AddrAS.f__tr_stored_block + 0x350)) : word) M s6a_rom)
    /\ BR6a F mem0 S p PBL M sb_s2 /\ FRMA regs M /\ agree_out Fhd mem M
    /\ (forall x, mem x <> None -> M x <> None)
    /\ getr R 2 = zw (sp + -32) /\ getr R 8 = zw len /\ getr R 9 = zw (S + 40)
    /\ getr R 18 = zw ((S + 40) / 2 ^ 3 + 2147450880) /\ getr R 10 = zw (S + 16)
    /\ getr R 13 = zw ((S + 16) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw bufp
    /\ (forall r : reg, reg_in r hd_clob = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P11 P12 P13 P2 P1.
  destruct (Z.leb_spec bv 5) as [CA|CA]; [|destruct (Z.leb_spec bv 13) as [CB|CB]].
  - exact (hdA_1 regs P10 P11 P12 P13 P2 P1 CA).
  - exact (hdA_2 regs P10 P11 P12 P13 P2 P1 CA CB).
  - exact (hdA_3 regs P10 P11 P12 P13 P2 P1 CA CB).
Qed.

End WalkSB.
End FXG.
