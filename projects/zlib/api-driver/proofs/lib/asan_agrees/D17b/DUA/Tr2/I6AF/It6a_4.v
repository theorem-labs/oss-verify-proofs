(*      SPEED EDITION (           ,           , proof only; old statements SAME; new helper lemmas blk_OV_b / blk_OV_c / blk_OV_d): step 3 (LiaFastL, text-local), text-local open split + access hook, blk_OV cut by stage, per-goal sc closers; zify flag lines #[local] (           ) *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's              (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's over-subscription check (            +0x314 .. +0x418),
   unrolled over len = 1 .. 15 (unchecked frame reads): left = 2 left - count[len], -1 at the first negative left;
   at len 15 an incomplete set is -1 too on this path (max >= 2, a1 = 0). [ovl cnt k] is left after len k and
   [ovfail cnt k] says some left up to k went negative; ovl_left_rec links them to ItableModel.left_rec. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItMemA It6a_1.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*      step 3 (    , text-local): LiaFastL ed.4's lia_fast for this text only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
(*      (           ): TEXT-LOCAL fast path for symexF's access goals, through E1/SymEx2F's documented hook
   symexF_acc_hook0 (redefined with ::=, #[local]: importers keep the engine's own fail). For an access at address a it
   tries only the rng facts whose base occurs in a and whose form (shadow or not) matches a's, and runs each arithmetic side
   goal first over an EMPTY context (the address terms are linear in the block base and constants), then over the whole
   context. When it fails, symexF_acc's own search runs as before, so every access the engine closed is still closed. *)
Local Ltac accq_clear := let X := fresh "accq" in pose proof I as X; clear - X.
Local Ltac accq_lia := first [ solve [ accq_clear; lia ] | lia ].
Local Ltac accq_dlia := first [ solve [ accq_clear; Z.div_mod_to_equations; lia ] | Z.div_mod_to_equations; lia ].
#[local] Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
    lazymatch a with
    | zw (?X / 2 ^ 3 + ?c) =>
        match goal with
        | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
            let b := lazymatch P with ?v + _ => v | ?v => v end in
            lazymatch X with context [b] => idtac end;
            eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n); [exact H | reflexivity | accq_lia | accq_dlia]
        end
    | _ =>
        match goal with
        | H : rng RNG ?lo ?len |- _ =>
            lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
            let b := lazymatch lo with ?v + _ => v | ?v => v end in
            lazymatch a with context [b] => idtac end;
            eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | accq_lia | accq_lia]
        end
    end
  end.

Fixpoint ovl (cnt : arr) (k : nat) : Z :=
  match k with O => 1 | S k' => 2 * ovl cnt k' - arr_get cnt (Z.of_nat (S k')) end.
Fixpoint ovfail (cnt : arr) (k : nat) : bool :=
  match k with O => false | S k' => ovfail cnt k' || (ovl cnt (S k') <? 0) end.

Lemma ovfail_mono : forall cnt k j, ovfail cnt k = true -> (k <= j)%nat -> ovfail cnt j = true.
Proof.
  intros cnt k j H Hkj. induction Hkj as [|j Hkj IH]; [exact H|]. cbn [ovfail]. rewrite IH. reflexivity.
Qed.

Lemma ovl_left_rec_gen : forall cnt n k, (k + S n = 16)%nat -> ovfail cnt k = false ->
  left_rec cnt (S n) (Z.of_nat k + 1) (ovl cnt k) = if ovfail cnt 15 then None else Some (ovl cnt 15).
Proof.
  intros cnt n. induction n as [|n IH]; intros k Hk Hf.
  - assert (k = 15%nat) by lia. subst k. rewrite Hf. cbn [left_rec]. unfold MAXBITS. reflexivity.
  - rewrite left_rec_S. unfold MAXBITS.
    replace (Z.of_nat k + 1 <=? 15) with true by (symmetry; apply Z.leb_le; lia).
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
    assert (Eo : ovl cnt k * 2 - arr_get cnt (Z.of_nat k + 1) = ovl cnt (S k)).
    { cbn [ovl]. rewrite Nat2Z.inj_succ, <- Z.add_1_r. lia. }
    rewrite Eo. destruct (Z.ltb_spec (ovl cnt (S k)) 0) as [Hn|Hp].
    + replace (ovfail cnt 15) with true; [reflexivity|].
      symmetry. apply (ovfail_mono cnt (S k)); [cbn [ovfail]; rewrite Hf; cbn [orb]; apply Z.ltb_lt; exact Hn | lia].
    + replace (Z.of_nat k + 1 + 1) with (Z.of_nat (S k) + 1) by lia.
      apply IH; [lia|]. cbn [ovfail]. rewrite Hf. cbn [orb]. apply Z.ltb_ge. exact Hp.
Qed.

Lemma ovl_left_rec : forall cnt, left_rec cnt 16 1 1 = if ovfail cnt 15 then None else Some (ovl cnt 15).
Proof. intros cnt. exact (ovl_left_rec_gen cnt 15 0 eq_refl eq_refl). Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition itC4 : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0xac4)); (addr! (AddrA.f_inflate_table + 0x418))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation KC := (KCb spb s1 pb S lo codes F cty).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B.
(* the footprint (I6AF/ItFpA): found by instance search at the call sites *)
Context {RNG : footprint} {FPI : itfp RNG S F s1}.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac guards := lazymatch goal with |- @ex _ _ => idtac | |- _ => first [brc | mlia | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac kcb_destr HK := destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K25 & K27).
Local Ltac arr_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = arr_get ?A ?j =>
      match goal with
      | H : cells sg m ?P 2 2%nat ?n (arr_get A) |- _ =>
          eapply (u16_read_at sg m P n (arr_get A) j a (arr_get A j) H); [lia | | lia | reflexivity];
          match goal with Hb : forall i, 0 <= i < _ -> 0 <= arr_get A i < _ |- _ => pose proof (Hb j ltac:(lia)); lia end
      end
  end.
(* one exit of the check: the run, its side goals, the post *)
Local Ltac ov_run dirs rds m regs cnt Bc HK' R HR Hfr Hms :=
  symexF s6a_segs itC4 80%nat dirs rds
    [(23, EVar 32%nat); (11, ELit 0); (24, EVar 48%nat)]
    [(32%nat, 2^63); (33%nat, 2^15); (34%nat, 2^15); (35%nat, 2^15); (36%nat, 2^15); (37%nat, 2^15); (38%nat, 2^15);
     (39%nat, 2^15); (40%nat, 2^15); (41%nat, 2^15); (42%nat, 2^15); (43%nat, 2^15); (44%nat, 2^15); (45%nat, 2^15);
     (46%nat, 2^15); (47%nat, 2^15); (48%nat, 4)] NoRegions
    [F + 32; arr_get cnt 1; arr_get cnt 2; arr_get cnt 3; arr_get cnt 4; arr_get cnt 5; arr_get cnt 6; arr_get cnt 7;
     arr_get cnt 8; arr_get cnt 9; arr_get cnt 10; arr_get cnt 11; arr_get cnt 12; arr_get cnt 13; arr_get cnt 14;
     arr_get cnt 15; cty] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrA.f_inflate_table + 0x314)) : word) m s6a_rom) R HR Hfr Hms;
  try side; try arr_rd; try symex_read_auto;
  try (match goal with |- context [arr_get cnt ?j] => pose proof (Bc j ltac:(lia)); lia end);
  guards;
  lazymatch goal with
  | |- exists (_ : bvmap 5 word), _ =>
      exists R; split; [exact Hms|]; split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|];
      split; [intros Hc; first [discriminate Hc |
                let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; first [lia | brc | mlia]]|];
      fr_weak Hfr
  | |- ?G => idtac "OV-LEFT" G
  end.
(*      (           ): TEXT-LOCAL symexF_open = E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins,
   Hvb, Hfb, Hsok, Hacc) are left OPEN (branch idtac); the main branch finishes in the same sentence. Goals after it: 1 sc,
   2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal. Close them LAST FIRST with the branch tactics word for word:
   6: obF_acc. 5: obF_sok. 4: obF_fb. 3: obF_vb. 2: obF_pins. 1: obF_sc. The engine is unchanged (    (1)). *)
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
Local Ltac obF_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
(*      (           ): ov_run split into its run (ov_open, assertions open) and its post (ov_post, word for word) *)
Local Ltac ov_open dirs rds m regs cnt R HR Hfr Hms :=
  symexF_open s6a_segs itC4 80%nat dirs rds
    [(23, EVar 32%nat); (11, ELit 0); (24, EVar 48%nat)]
    [(32%nat, 2^63); (33%nat, 2^15); (34%nat, 2^15); (35%nat, 2^15); (36%nat, 2^15); (37%nat, 2^15); (38%nat, 2^15);
     (39%nat, 2^15); (40%nat, 2^15); (41%nat, 2^15); (42%nat, 2^15); (43%nat, 2^15); (44%nat, 2^15); (45%nat, 2^15);
     (46%nat, 2^15); (47%nat, 2^15); (48%nat, 4)] NoRegions
    [F + 32; arr_get cnt 1; arr_get cnt 2; arr_get cnt 3; arr_get cnt 4; arr_get cnt 5; arr_get cnt 6; arr_get cnt 7;
     arr_get cnt 8; arr_get cnt 9; arr_get cnt 10; arr_get cnt 11; arr_get cnt 12; arr_get cnt 13; arr_get cnt 14;
     arr_get cnt 15; cty] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrA.f_inflate_table + 0x314)) : word) m s6a_rom) R HR Hfr Hms.
Local Ltac ov_post m regs cnt Bc HK' R HR Hfr Hms :=
  try side; try arr_rd; try symex_read_auto;
  try (match goal with |- context [arr_get cnt ?j] => pose proof (Bc j ltac:(lia)); lia end);
  guards;
  lazymatch goal with
  | |- exists (_ : bvmap 5 word), _ =>
      exists R; split; [exact Hms|]; split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|];
      split; [intros Hc; first [discriminate Hc |
                let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; first [lia | brc | mlia]]|];
      fr_weak Hfr
  | |- ?G => idtac "OV-LEFT" G
  end.

(** OV: +0x314 -> +0xab8 (a0 = -1: over-subscribed, or incomplete) / +0x418 (complete) *)
(*     (4) Qed split (           , proof only): blk_OV's seventeen runs in four lemmas by stage (1-8 here, 9-12 in
   blk_OV_b, 13-14 in blk_OV_c, 15-16 in blk_OV_d); each part takes the earlier stages' facts and the condition they leave *)
Lemma blk_OV_d : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= cty < 4 -> getr regs 11 = zw 0 ->
  0 <= ovl cnt 1 -> 0 <= ovl cnt 2 -> 0 <= ovl cnt 3 -> 0 <= ovl cnt 4 -> 0 <= ovl cnt 5 -> 0 <= ovl cnt 6 -> 0 <= ovl cnt 7 -> 0 <= ovl cnt 8 -> 0 <= ovl cnt 9 -> 0 <= ovl cnt 10 -> 0 <= ovl cnt 11 -> 0 <= ovl cnt 12 -> 0 <= ovl cnt 13 -> 0 <= ovl cnt 14 -> 
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x314)) : word) m s6a_rom)
              (mkst R (if (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) then ((waddr! (AddrA.f_inflate_table + 0xac4)) : word)
                       else ((waddr! (AddrA.f_inflate_table + 0x418)) : word)) m s6a_rom)
   /\ KC R /\ ((ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) = true -> getr R 10 = zw (-1))
   /\ (forall r, reg_in r [5; 10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof HK as HK'. kcb_destr HK.
  cbn [ovfail orb].
  (* B6 (C): ONE generic fix step of ovl over a bound k, and each of the fifteen by its instance, in place of fifteen
     bare reflexivity (the kernel reduced the Z.sub side through ovl cnt 14, 13 .. symbolically at every level:
     about 3.4 times more per k; a proof-only change) *)
  assert (LS : forall k : nat, ovl cnt (Datatypes.S k) = 2 * ovl cnt k - arr_get cnt (Z.of_nat (Datatypes.S k)))
    by (intros k; reflexivity).
  assert (L1 : ovl cnt 1 = 2 * ovl cnt 0 - arr_get cnt 1) by exact (LS 0%nat).
  assert (L2 : ovl cnt 2 = 2 * ovl cnt 1 - arr_get cnt 2) by exact (LS 1%nat).
  assert (L3 : ovl cnt 3 = 2 * ovl cnt 2 - arr_get cnt 3) by exact (LS 2%nat).
  assert (L4 : ovl cnt 4 = 2 * ovl cnt 3 - arr_get cnt 4) by exact (LS 3%nat).
  assert (L5 : ovl cnt 5 = 2 * ovl cnt 4 - arr_get cnt 5) by exact (LS 4%nat).
  assert (L6 : ovl cnt 6 = 2 * ovl cnt 5 - arr_get cnt 6) by exact (LS 5%nat).
  assert (L7 : ovl cnt 7 = 2 * ovl cnt 6 - arr_get cnt 7) by exact (LS 6%nat).
  assert (L8 : ovl cnt 8 = 2 * ovl cnt 7 - arr_get cnt 8) by exact (LS 7%nat).
  assert (L9 : ovl cnt 9 = 2 * ovl cnt 8 - arr_get cnt 9) by exact (LS 8%nat).
  assert (L10 : ovl cnt 10 = 2 * ovl cnt 9 - arr_get cnt 10) by exact (LS 9%nat).
  assert (L11 : ovl cnt 11 = 2 * ovl cnt 10 - arr_get cnt 11) by exact (LS 10%nat).
  assert (L12 : ovl cnt 12 = 2 * ovl cnt 11 - arr_get cnt 12) by exact (LS 11%nat).
  assert (L13 : ovl cnt 13 = 2 * ovl cnt 12 - arr_get cnt 13) by exact (LS 12%nat).
  assert (L14 : ovl cnt 14 = 2 * ovl cnt 13 - arr_get cnt 14) by exact (LS 13%nat).
  assert (L15 : ovl cnt 15 = 2 * ovl cnt 14 - arr_get cnt 15) by exact (LS 14%nat).
  clear LS.
  assert (L0 : ovl cnt 0 = 1) by reflexivity.
  pose proof (Bc 1 ltac:(lia)). pose proof (Bc 2 ltac:(lia)). pose proof (Bc 3 ltac:(lia)). pose proof (Bc 4 ltac:(lia)).
  pose proof (Bc 5 ltac:(lia)). pose proof (Bc 6 ltac:(lia)). pose proof (Bc 7 ltac:(lia)). pose proof (Bc 8 ltac:(lia)).
  pose proof (Bc 9 ltac:(lia)). pose proof (Bc 10 ltac:(lia)). pose proof (Bc 11 ltac:(lia)). pose proof (Bc 12 ltac:(lia)).
  pose proof (Bc 13 ltac:(lia)). pose proof (Bc 14 ltac:(lia)). pose proof (Bc 15 ltac:(lia)).
  destruct (Z.ltb_spec (ovl cnt 15) 0) as [N15|P15]; cbn [orb negb].
  { ov_open [false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
       RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat);
       RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    30: (symex_cbn; symex_auto).
    29: (symex_cbn; symex_auto).
    28: (symex_cbn; symex_auto).
    27: (symex_cbn; symex_auto).
    26: (symex_cbn; symex_auto).
    25: (symex_cbn; symex_auto).
    24: (symex_cbn; symex_auto).
    23: (symex_cbn; symex_auto).
    22: (symex_cbn; symex_auto).
    21: (symex_cbn; symex_auto).
    20: (symex_cbn; symex_auto).
    19: (symex_cbn; symex_auto).
    18: (symex_cbn; symex_auto).
    17: (symex_cbn; symex_auto).
    16: (symex_cbn; symex_auto).
    15: (symex_cbn; symex_auto).
    14: (symex_cbn; symex_auto).
    13: (symex_cbn; symex_auto).
    12: (symex_cbn; symex_auto).
    11: (symex_cbn; symex_auto).
    10: (symex_cbn; symex_auto).
    9: (symex_cbn; symex_auto).
    8: (symex_cbn; symex_auto).
    7: (symex_cbn; symex_auto).
    6: (symex_cbn; symex_auto).
    5: (symex_cbn; symex_auto).
    4: (symex_cbn; symex_auto).
    3: (symex_cbn; symex_auto).
    2: (symex_cbn; symex_auto).
    1: (symex_cbn; symex_auto).
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  destruct (Z.eqb_spec (ovl cnt 15) 0) as [E15|E15]; cbn [orb negb].
  { ov_open [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
       RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat);
       RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    31: (symex_cbn; symex_auto).
    30: (symex_cbn; symex_auto).
    29: (symex_cbn; symex_auto).
    28: (symex_cbn; symex_auto).
    27: (symex_cbn; symex_auto).
    26: (symex_cbn; symex_auto).
    25: (symex_cbn; symex_auto).
    24: (symex_cbn; symex_auto).
    23: (symex_cbn; symex_auto).
    22: (symex_cbn; symex_auto).
    21: (symex_cbn; symex_auto).
    20: (symex_cbn; symex_auto).
    19: (symex_cbn; symex_auto).
    18: (symex_cbn; symex_auto).
    17: (symex_cbn; symex_auto).
    16: (symex_cbn; symex_auto).
    15: (symex_cbn; symex_auto).
    14: (symex_cbn; symex_auto).
    13: (symex_cbn; symex_auto).
    12: (symex_cbn; symex_auto).
    11: (symex_cbn; symex_auto).
    10: (symex_cbn; symex_auto).
    9: (symex_cbn; symex_auto).
    8: (symex_cbn; symex_auto).
    7: (symex_cbn; symex_auto).
    6: (symex_cbn; symex_auto).
    5: (symex_cbn; symex_auto).
    4: (symex_cbn; symex_auto).
    3: (symex_cbn; symex_auto).
    2: (symex_cbn; symex_auto).
    1: (symex_cbn; symex_auto).
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  { ov_open [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
       RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat);
       RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    32: (symex_cbn; symex_auto).
    31: (symex_cbn; symex_auto).
    30: (symex_cbn; symex_auto).
    29: (symex_cbn; symex_auto).
    28: (symex_cbn; symex_auto).
    27: (symex_cbn; symex_auto).
    26: (symex_cbn; symex_auto).
    25: (symex_cbn; symex_auto).
    24: (symex_cbn; symex_auto).
    23: (symex_cbn; symex_auto).
    22: (symex_cbn; symex_auto).
    21: (symex_cbn; symex_auto).
    20: (symex_cbn; symex_auto).
    19: (symex_cbn; symex_auto).
    18: (symex_cbn; symex_auto).
    17: (symex_cbn; symex_auto).
    16: (symex_cbn; symex_auto).
    15: (symex_cbn; symex_auto).
    14: (symex_cbn; symex_auto).
    13: (symex_cbn; symex_auto).
    12: (symex_cbn; symex_auto).
    11: (symex_cbn; symex_auto).
    10: (symex_cbn; symex_auto).
    9: (symex_cbn; symex_auto).
    8: (symex_cbn; symex_auto).
    7: (symex_cbn; symex_auto).
    6: (symex_cbn; symex_auto).
    5: (symex_cbn; symex_auto).
    4: (symex_cbn; symex_auto).
    3: (symex_cbn; symex_auto).
    2: (symex_cbn; symex_auto).
    1: (symex_cbn; symex_auto).
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
Qed.
Lemma blk_OV_c : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= cty < 4 -> getr regs 11 = zw 0 ->
  0 <= ovl cnt 1 -> 0 <= ovl cnt 2 -> 0 <= ovl cnt 3 -> 0 <= ovl cnt 4 -> 0 <= ovl cnt 5 -> 0 <= ovl cnt 6 -> 0 <= ovl cnt 7 -> 0 <= ovl cnt 8 -> 0 <= ovl cnt 9 -> 0 <= ovl cnt 10 -> 0 <= ovl cnt 11 -> 0 <= ovl cnt 12 -> 
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x314)) : word) m s6a_rom)
              (mkst R (if (ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) then ((waddr! (AddrA.f_inflate_table + 0xac4)) : word)
                       else ((waddr! (AddrA.f_inflate_table + 0x418)) : word)) m s6a_rom)
   /\ KC R /\ ((ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) = true -> getr R 10 = zw (-1))
   /\ (forall r, reg_in r [5; 10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof HK as HK'. kcb_destr HK.
  cbn [ovfail orb].
  (* B6 (C): ONE generic fix step of ovl over a bound k, and each of the fifteen by its instance, in place of fifteen
     bare reflexivity (the kernel reduced the Z.sub side through ovl cnt 14, 13 .. symbolically at every level:
     about 3.4 times more per k; a proof-only change) *)
  assert (LS : forall k : nat, ovl cnt (Datatypes.S k) = 2 * ovl cnt k - arr_get cnt (Z.of_nat (Datatypes.S k)))
    by (intros k; reflexivity).
  assert (L1 : ovl cnt 1 = 2 * ovl cnt 0 - arr_get cnt 1) by exact (LS 0%nat).
  assert (L2 : ovl cnt 2 = 2 * ovl cnt 1 - arr_get cnt 2) by exact (LS 1%nat).
  assert (L3 : ovl cnt 3 = 2 * ovl cnt 2 - arr_get cnt 3) by exact (LS 2%nat).
  assert (L4 : ovl cnt 4 = 2 * ovl cnt 3 - arr_get cnt 4) by exact (LS 3%nat).
  assert (L5 : ovl cnt 5 = 2 * ovl cnt 4 - arr_get cnt 5) by exact (LS 4%nat).
  assert (L6 : ovl cnt 6 = 2 * ovl cnt 5 - arr_get cnt 6) by exact (LS 5%nat).
  assert (L7 : ovl cnt 7 = 2 * ovl cnt 6 - arr_get cnt 7) by exact (LS 6%nat).
  assert (L8 : ovl cnt 8 = 2 * ovl cnt 7 - arr_get cnt 8) by exact (LS 7%nat).
  assert (L9 : ovl cnt 9 = 2 * ovl cnt 8 - arr_get cnt 9) by exact (LS 8%nat).
  assert (L10 : ovl cnt 10 = 2 * ovl cnt 9 - arr_get cnt 10) by exact (LS 9%nat).
  assert (L11 : ovl cnt 11 = 2 * ovl cnt 10 - arr_get cnt 11) by exact (LS 10%nat).
  assert (L12 : ovl cnt 12 = 2 * ovl cnt 11 - arr_get cnt 12) by exact (LS 11%nat).
  assert (L13 : ovl cnt 13 = 2 * ovl cnt 12 - arr_get cnt 13) by exact (LS 12%nat).
  assert (L14 : ovl cnt 14 = 2 * ovl cnt 13 - arr_get cnt 14) by exact (LS 13%nat).
  assert (L15 : ovl cnt 15 = 2 * ovl cnt 14 - arr_get cnt 15) by exact (LS 14%nat).
  clear LS.
  assert (L0 : ovl cnt 0 = 1) by reflexivity.
  pose proof (Bc 1 ltac:(lia)). pose proof (Bc 2 ltac:(lia)). pose proof (Bc 3 ltac:(lia)). pose proof (Bc 4 ltac:(lia)).
  pose proof (Bc 5 ltac:(lia)). pose proof (Bc 6 ltac:(lia)). pose proof (Bc 7 ltac:(lia)). pose proof (Bc 8 ltac:(lia)).
  pose proof (Bc 9 ltac:(lia)). pose proof (Bc 10 ltac:(lia)). pose proof (Bc 11 ltac:(lia)). pose proof (Bc 12 ltac:(lia)).
  pose proof (Bc 13 ltac:(lia)). pose proof (Bc 14 ltac:(lia)). pose proof (Bc 15 ltac:(lia)).
  destruct (Z.ltb_spec (ovl cnt 13) 0) as [N13|P13]; cbn [orb negb].
  { ov_open [false; false; false; false; false; false; false; false; false; false; false; false; true] [RVal (EVar 33%nat);
      RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
      RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    26: (symex_cbn; symex_auto).
    25: (symex_cbn; symex_auto).
    24: (symex_cbn; symex_auto).
    23: (symex_cbn; symex_auto).
    22: (symex_cbn; symex_auto).
    21: (symex_cbn; symex_auto).
    20: (symex_cbn; symex_auto).
    19: (symex_cbn; symex_auto).
    18: (symex_cbn; symex_auto).
    17: (symex_cbn; symex_auto).
    16: (symex_cbn; symex_auto).
    15: (symex_cbn; symex_auto).
    14: (symex_cbn; symex_auto).
    13: (symex_cbn; symex_auto).
    12: (symex_cbn; symex_auto).
    11: (symex_cbn; symex_auto).
    10: (symex_cbn; symex_auto).
    9: (symex_cbn; symex_auto).
    8: (symex_cbn; symex_auto).
    7: (symex_cbn; symex_auto).
    6: (symex_cbn; symex_auto).
    5: (symex_cbn; symex_auto).
    4: (symex_cbn; symex_auto).
    3: (symex_cbn; symex_auto).
    2: (symex_cbn; symex_auto).
    1: (symex_cbn; symex_auto).
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  destruct (Z.ltb_spec (ovl cnt 14) 0) as [N14|P14]; cbn [orb negb].
  { ov_open [false; false; false; false; false; false; false; false; false; false; false; false; false; true] [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
       RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat);
       RVal (EVar 45%nat); RVal (EVar 46%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    28: (symex_cbn; symex_auto).
    27: (symex_cbn; symex_auto).
    26: (symex_cbn; symex_auto).
    25: (symex_cbn; symex_auto).
    24: (symex_cbn; symex_auto).
    23: (symex_cbn; symex_auto).
    22: (symex_cbn; symex_auto).
    21: (symex_cbn; symex_auto).
    20: (symex_cbn; symex_auto).
    19: (symex_cbn; symex_auto).
    18: (symex_cbn; symex_auto).
    17: (symex_cbn; symex_auto).
    16: (symex_cbn; symex_auto).
    15: (symex_cbn; symex_auto).
    14: (symex_cbn; symex_auto).
    13: (symex_cbn; symex_auto).
    12: (symex_cbn; symex_auto).
    11: (symex_cbn; symex_auto).
    10: (symex_cbn; symex_auto).
    9: (symex_cbn; symex_auto).
    8: (symex_cbn; symex_auto).
    7: (symex_cbn; symex_auto).
    6: (symex_cbn; symex_auto).
    5: (symex_cbn; symex_auto).
    4: (symex_cbn; symex_auto).
    3: (symex_cbn; symex_auto).
    2: (symex_cbn; symex_auto).
    1: (symex_cbn; symex_auto).
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  exact (blk_OV_d m cnt wk tb nxt bt SV regs HK' HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14).
Qed.
Lemma blk_OV_b : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= cty < 4 -> getr regs 11 = zw 0 ->
  0 <= ovl cnt 1 -> 0 <= ovl cnt 2 -> 0 <= ovl cnt 3 -> 0 <= ovl cnt 4 -> 0 <= ovl cnt 5 -> 0 <= ovl cnt 6 -> 0 <= ovl cnt 7 -> 0 <= ovl cnt 8 -> 
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x314)) : word) m s6a_rom)
              (mkst R (if (ovl cnt 9 <? 0) || (ovl cnt 10 <? 0) || (ovl cnt 11 <? 0) || (ovl cnt 12 <? 0) || (ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) then ((waddr! (AddrA.f_inflate_table + 0xac4)) : word)
                       else ((waddr! (AddrA.f_inflate_table + 0x418)) : word)) m s6a_rom)
   /\ KC R /\ ((ovl cnt 9 <? 0) || (ovl cnt 10 <? 0) || (ovl cnt 11 <? 0) || (ovl cnt 12 <? 0) || (ovl cnt 13 <? 0) || (ovl cnt 14 <? 0) || (ovl cnt 15 <? 0) || negb (ovl cnt 15 =? 0) = true -> getr R 10 = zw (-1))
   /\ (forall r, reg_in r [5; 10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof HK as HK'. kcb_destr HK.
  cbn [ovfail orb].
  (* B6 (C): ONE generic fix step of ovl over a bound k, and each of the fifteen by its instance, in place of fifteen
     bare reflexivity (the kernel reduced the Z.sub side through ovl cnt 14, 13 .. symbolically at every level:
     about 3.4 times more per k; a proof-only change) *)
  assert (LS : forall k : nat, ovl cnt (Datatypes.S k) = 2 * ovl cnt k - arr_get cnt (Z.of_nat (Datatypes.S k)))
    by (intros k; reflexivity).
  assert (L1 : ovl cnt 1 = 2 * ovl cnt 0 - arr_get cnt 1) by exact (LS 0%nat).
  assert (L2 : ovl cnt 2 = 2 * ovl cnt 1 - arr_get cnt 2) by exact (LS 1%nat).
  assert (L3 : ovl cnt 3 = 2 * ovl cnt 2 - arr_get cnt 3) by exact (LS 2%nat).
  assert (L4 : ovl cnt 4 = 2 * ovl cnt 3 - arr_get cnt 4) by exact (LS 3%nat).
  assert (L5 : ovl cnt 5 = 2 * ovl cnt 4 - arr_get cnt 5) by exact (LS 4%nat).
  assert (L6 : ovl cnt 6 = 2 * ovl cnt 5 - arr_get cnt 6) by exact (LS 5%nat).
  assert (L7 : ovl cnt 7 = 2 * ovl cnt 6 - arr_get cnt 7) by exact (LS 6%nat).
  assert (L8 : ovl cnt 8 = 2 * ovl cnt 7 - arr_get cnt 8) by exact (LS 7%nat).
  assert (L9 : ovl cnt 9 = 2 * ovl cnt 8 - arr_get cnt 9) by exact (LS 8%nat).
  assert (L10 : ovl cnt 10 = 2 * ovl cnt 9 - arr_get cnt 10) by exact (LS 9%nat).
  assert (L11 : ovl cnt 11 = 2 * ovl cnt 10 - arr_get cnt 11) by exact (LS 10%nat).
  assert (L12 : ovl cnt 12 = 2 * ovl cnt 11 - arr_get cnt 12) by exact (LS 11%nat).
  assert (L13 : ovl cnt 13 = 2 * ovl cnt 12 - arr_get cnt 13) by exact (LS 12%nat).
  assert (L14 : ovl cnt 14 = 2 * ovl cnt 13 - arr_get cnt 14) by exact (LS 13%nat).
  assert (L15 : ovl cnt 15 = 2 * ovl cnt 14 - arr_get cnt 15) by exact (LS 14%nat).
  clear LS.
  assert (L0 : ovl cnt 0 = 1) by reflexivity.
  pose proof (Bc 1 ltac:(lia)). pose proof (Bc 2 ltac:(lia)). pose proof (Bc 3 ltac:(lia)). pose proof (Bc 4 ltac:(lia)).
  pose proof (Bc 5 ltac:(lia)). pose proof (Bc 6 ltac:(lia)). pose proof (Bc 7 ltac:(lia)). pose proof (Bc 8 ltac:(lia)).
  pose proof (Bc 9 ltac:(lia)). pose proof (Bc 10 ltac:(lia)). pose proof (Bc 11 ltac:(lia)). pose proof (Bc 12 ltac:(lia)).
  pose proof (Bc 13 ltac:(lia)). pose proof (Bc 14 ltac:(lia)). pose proof (Bc 15 ltac:(lia)).
  destruct (Z.ltb_spec (ovl cnt 9) 0) as [N9|P9]; cbn [orb negb].
  { ov_open [false; false; false; false; false; false; false; false; true] [RVal (EVar 33%nat); RVal (EVar 34%nat);
      RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat);
      RVal (EVar 41%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    18: (symex_cbn; symex_auto).
    17: (symex_cbn; symex_auto).
    16: (symex_cbn; symex_auto).
    15: (symex_cbn; symex_auto).
    14: (symex_cbn; symex_auto).
    13: (symex_cbn; symex_auto).
    12: (symex_cbn; symex_auto).
    11: (symex_cbn; symex_auto).
    10: (symex_cbn; symex_auto).
    9: (symex_cbn; symex_auto).
    8: (symex_cbn; symex_auto).
    7: (symex_cbn; symex_auto).
    6: (symex_cbn; symex_auto).
    5: (symex_cbn; symex_auto).
    4: (symex_cbn; symex_auto).
    3: (symex_cbn; symex_auto).
    2: (symex_cbn; symex_auto).
    1: (symex_cbn; symex_auto).
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  destruct (Z.ltb_spec (ovl cnt 10) 0) as [N10|P10]; cbn [orb negb].
  { ov_open [false; false; false; false; false; false; false; false; false; true] [RVal (EVar 33%nat); RVal (EVar 34%nat);
      RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat);
      RVal (EVar 41%nat); RVal (EVar 42%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    20: (symex_cbn; symex_auto).
    19: (symex_cbn; symex_auto).
    18: (symex_cbn; symex_auto).
    17: (symex_cbn; symex_auto).
    16: (symex_cbn; symex_auto).
    15: (symex_cbn; symex_auto).
    14: (symex_cbn; symex_auto).
    13: (symex_cbn; symex_auto).
    12: (symex_cbn; symex_auto).
    11: (symex_cbn; symex_auto).
    10: (symex_cbn; symex_auto).
    9: (symex_cbn; symex_auto).
    8: (symex_cbn; symex_auto).
    7: (symex_cbn; symex_auto).
    6: (symex_cbn; symex_auto).
    5: (symex_cbn; symex_auto).
    4: (symex_cbn; symex_auto).
    3: (symex_cbn; symex_auto).
    2: (symex_cbn; symex_auto).
    1: (symex_cbn; symex_auto).
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  destruct (Z.ltb_spec (ovl cnt 11) 0) as [N11|P11]; cbn [orb negb].
  { ov_open [false; false; false; false; false; false; false; false; false; false; true] [RVal (EVar 33%nat);
      RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
      RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    22: (symex_cbn; symex_auto).
    21: (symex_cbn; symex_auto).
    20: (symex_cbn; symex_auto).
    19: (symex_cbn; symex_auto).
    18: (symex_cbn; symex_auto).
    17: (symex_cbn; symex_auto).
    16: (symex_cbn; symex_auto).
    15: (symex_cbn; symex_auto).
    14: (symex_cbn; symex_auto).
    13: (symex_cbn; symex_auto).
    12: (symex_cbn; symex_auto).
    11: (symex_cbn; symex_auto).
    10: (symex_cbn; symex_auto).
    9: (symex_cbn; symex_auto).
    8: (symex_cbn; symex_auto).
    7: (symex_cbn; symex_auto).
    6: (symex_cbn; symex_auto).
    5: (symex_cbn; symex_auto).
    4: (symex_cbn; symex_auto).
    3: (symex_cbn; symex_auto).
    2: (symex_cbn; symex_auto).
    1: (symex_cbn; symex_auto).
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  destruct (Z.ltb_spec (ovl cnt 12) 0) as [N12|P12]; cbn [orb negb].
  { ov_open [false; false; false; false; false; false; false; false; false; false; false; true] [RVal (EVar 33%nat);
      RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
      RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    24: (symex_cbn; symex_auto).
    23: (symex_cbn; symex_auto).
    22: (symex_cbn; symex_auto).
    21: (symex_cbn; symex_auto).
    20: (symex_cbn; symex_auto).
    19: (symex_cbn; symex_auto).
    18: (symex_cbn; symex_auto).
    17: (symex_cbn; symex_auto).
    16: (symex_cbn; symex_auto).
    15: (symex_cbn; symex_auto).
    14: (symex_cbn; symex_auto).
    13: (symex_cbn; symex_auto).
    12: (symex_cbn; symex_auto).
    11: (symex_cbn; symex_auto).
    10: (symex_cbn; symex_auto).
    9: (symex_cbn; symex_auto).
    8: (symex_cbn; symex_auto).
    7: (symex_cbn; symex_auto).
    6: (symex_cbn; symex_auto).
    5: (symex_cbn; symex_auto).
    4: (symex_cbn; symex_auto).
    3: (symex_cbn; symex_auto).
    2: (symex_cbn; symex_auto).
    1: (symex_cbn; symex_auto).
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  exact (blk_OV_c m cnt wk tb nxt bt SV regs HK' HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12).
Qed.
Lemma blk_OV : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= cty < 4 -> getr regs 11 = zw 0 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x314)) : word) m s6a_rom)
              (mkst R (if ovfail cnt 15 || negb (ovl cnt 15 =? 0) then ((waddr! (AddrA.f_inflate_table + 0xac4)) : word)
                       else ((waddr! (AddrA.f_inflate_table + 0x418)) : word)) m s6a_rom)
   /\ KC R /\ (ovfail cnt 15 || negb (ovl cnt 15 =? 0) = true -> getr R 10 = zw (-1))
   /\ (forall r, reg_in r [5; 10; 11; 16; 17]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hcty H11.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  pose proof HK as HK'. kcb_destr HK.
  cbn [ovfail orb].
  (* B6 (C): ONE generic fix step of ovl over a bound k, and each of the fifteen by its instance, in place of fifteen
     bare reflexivity (the kernel reduced the Z.sub side through ovl cnt 14, 13 .. symbolically at every level:
     about 3.4 times more per k; a proof-only change) *)
  assert (LS : forall k : nat, ovl cnt (Datatypes.S k) = 2 * ovl cnt k - arr_get cnt (Z.of_nat (Datatypes.S k)))
    by (intros k; reflexivity).
  assert (L1 : ovl cnt 1 = 2 * ovl cnt 0 - arr_get cnt 1) by exact (LS 0%nat).
  assert (L2 : ovl cnt 2 = 2 * ovl cnt 1 - arr_get cnt 2) by exact (LS 1%nat).
  assert (L3 : ovl cnt 3 = 2 * ovl cnt 2 - arr_get cnt 3) by exact (LS 2%nat).
  assert (L4 : ovl cnt 4 = 2 * ovl cnt 3 - arr_get cnt 4) by exact (LS 3%nat).
  assert (L5 : ovl cnt 5 = 2 * ovl cnt 4 - arr_get cnt 5) by exact (LS 4%nat).
  assert (L6 : ovl cnt 6 = 2 * ovl cnt 5 - arr_get cnt 6) by exact (LS 5%nat).
  assert (L7 : ovl cnt 7 = 2 * ovl cnt 6 - arr_get cnt 7) by exact (LS 6%nat).
  assert (L8 : ovl cnt 8 = 2 * ovl cnt 7 - arr_get cnt 8) by exact (LS 7%nat).
  assert (L9 : ovl cnt 9 = 2 * ovl cnt 8 - arr_get cnt 9) by exact (LS 8%nat).
  assert (L10 : ovl cnt 10 = 2 * ovl cnt 9 - arr_get cnt 10) by exact (LS 9%nat).
  assert (L11 : ovl cnt 11 = 2 * ovl cnt 10 - arr_get cnt 11) by exact (LS 10%nat).
  assert (L12 : ovl cnt 12 = 2 * ovl cnt 11 - arr_get cnt 12) by exact (LS 11%nat).
  assert (L13 : ovl cnt 13 = 2 * ovl cnt 12 - arr_get cnt 13) by exact (LS 12%nat).
  assert (L14 : ovl cnt 14 = 2 * ovl cnt 13 - arr_get cnt 14) by exact (LS 13%nat).
  assert (L15 : ovl cnt 15 = 2 * ovl cnt 14 - arr_get cnt 15) by exact (LS 14%nat).
  clear LS.
  assert (L0 : ovl cnt 0 = 1) by reflexivity.
  pose proof (Bc 1 ltac:(lia)). pose proof (Bc 2 ltac:(lia)). pose proof (Bc 3 ltac:(lia)). pose proof (Bc 4 ltac:(lia)).
  pose proof (Bc 5 ltac:(lia)). pose proof (Bc 6 ltac:(lia)). pose proof (Bc 7 ltac:(lia)). pose proof (Bc 8 ltac:(lia)).
  pose proof (Bc 9 ltac:(lia)). pose proof (Bc 10 ltac:(lia)). pose proof (Bc 11 ltac:(lia)). pose proof (Bc 12 ltac:(lia)).
  pose proof (Bc 13 ltac:(lia)). pose proof (Bc 14 ltac:(lia)). pose proof (Bc 15 ltac:(lia)).
  destruct (Z.ltb_spec (ovl cnt 1) 0) as [N1|P1]; cbn [orb negb].
  { ov_open [true] [RVal (EVar 33%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  destruct (Z.ltb_spec (ovl cnt 2) 0) as [N2|P2]; cbn [orb negb].
  { ov_open [false; true] [RVal (EVar 33%nat); RVal (EVar 34%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  destruct (Z.ltb_spec (ovl cnt 3) 0) as [N3|P3]; cbn [orb negb].
  { ov_open [false; false; true] [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  destruct (Z.ltb_spec (ovl cnt 4) 0) as [N4|P4]; cbn [orb negb].
  { ov_open [false; false; false; true] [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  destruct (Z.ltb_spec (ovl cnt 5) 0) as [N5|P5]; cbn [orb negb].
  { ov_open [false; false; false; false; true] [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat);
      RVal (EVar 36%nat); RVal (EVar 37%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  destruct (Z.ltb_spec (ovl cnt 6) 0) as [N6|P6]; cbn [orb negb].
  { ov_open [false; false; false; false; false; true] [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat);
      RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  destruct (Z.ltb_spec (ovl cnt 7) 0) as [N7|P7]; cbn [orb negb].
  { ov_open [false; false; false; false; false; false; true] [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat);
      RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  destruct (Z.ltb_spec (ovl cnt 8) 0) as [N8|P8]; cbn [orb negb].
  { ov_open [false; false; false; false; false; false; false; true] [RVal (EVar 33%nat); RVal (EVar 34%nat);
      RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)] m regs cnt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: ov_post m regs cnt Bc HK' R HR Hfr Hms. }
  exact (blk_OV_b m cnt wk tb nxt bt SV regs HK' HM Hcty H11 P1 P2 P3 P4 P5 P6 P7 P8).
Qed.
End Walk.
End FXG.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
