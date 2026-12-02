(*                             /     (4) speed edition (proof only, statements SAME): blk_MX's one 15-run sentence (72-115 s u) as one bullet per case, the max search's zero facts specialized per case (zspec), each run by a text-local symexF_open (mx_open, six assertions one sentence each) with the post mx_post word for word, a text-local #[local] symexF_acc_hook0 fast path, and blk_MX's Qed split into blk_MX_hi / blk_MX_mid / blk_MX_lo (five cases each; blk_MX itself unchanged, proved from them); c17 worst sentence 1.53 s u *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's              (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table after the count loop (            +0x1e0 .. +0x2d0): *bits
   (its shadow check is shz0: pb is in the state block) and the unrolled max search over count[15] .. count[2], which
   reads the frame without checks. max >= 2 goes on to the root / min code at +0x2d0; max <= 1 to +0xc14 (count[1] /
   no symbols). One symex run per max (ItableModel.find_max_rec_spec gives which counts are zero). *)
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
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition itC2 : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x2d0)); (addr! (AddrA.f_inflate_table + 0xc18))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation KC := (KCb spb s1 pb S lo codes F cty).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B.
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
(*      (           ): the zero facts of the max search as equalities for the case at hand (premise by lia), the
   others cleared, so that no lia of the run case-splits over the 14 implications *)
Local Ltac zspec :=
  repeat match goal with
  | H : ?a < ?j <= ?b -> arr_get ?c ?j = 0 |- _ =>
      first [ let H' := fresh "Zs" in assert (H' : arr_get c j = 0) by (apply H; lia); clear H
            | clear H ]
  end.
(* a u16 read of an array element whose index the run's value names (arr_get A j) *)
Local Ltac arr_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = arr_get ?A ?j =>
      match goal with
      | H : cells sg m ?P 2 2%nat ?n (arr_get A) |- _ =>
          eapply (u16_read_at sg m P n (arr_get A) j a (arr_get A j) H); [lia | | lia | reflexivity];
          match goal with Hb : forall i, 0 <= i < _ -> 0 <= arr_get A i < _ |- _ => pose proof (Hb j ltac:(lia)); lia end
      end
  end.
(* one max case: the run, its side goals, and the post (all in one Ltac, so the run's names stay bound) *)
Local Ltac mx_run dirs rds m regs cnt bt Bc HK' R HR Hfr Hms :=
  symexF s6a_segs itC2 60%nat dirs rds
    [(19, EVar 32%nat); (23, EVar 33%nat); (20, ELit 2147450880)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^15); (36%nat, 2^15); (37%nat, 2^15); (38%nat, 2^15);
     (39%nat, 2^15); (40%nat, 2^15); (41%nat, 2^15); (42%nat, 2^15); (43%nat, 2^15); (44%nat, 2^15); (45%nat, 2^15);
     (46%nat, 2^15); (47%nat, 2^15); (48%nat, 2^15); (49%nat, 2^15)] NoRegions
    [pb; F + 32; bt; arr_get cnt 1; arr_get cnt 2; arr_get cnt 3; arr_get cnt 4; arr_get cnt 5; arr_get cnt 6;
     arr_get cnt 7; arr_get cnt 8; arr_get cnt 9; arr_get cnt 10; arr_get cnt 11; arr_get cnt 12; arr_get cnt 13;
     arr_get cnt 14; arr_get cnt 15] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrA.f_inflate_table + 0x1e0)) : word) m s6a_rom) R HR Hfr Hms;
  try side; try sh_rd; try arr_rd; try symex_read_auto;
  try (match goal with |- context [arr_get cnt ?j] => pose proof (Bc j ltac:(lia)); lia end);
  guards;
  lazymatch goal with
  | |- exists (_ : bvmap 5 word), _ =>
      exists R; split; [exact Hms|]; split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|];
      split; [let A := fresh "A" in symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; first [lia | brc | mlia]|];
      split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; first [lia | brc | mlia]|];
      split; [intros Hc; first [lia | let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; first [lia | brc | mlia]]|];
      fr_weak Hfr
  | |- ?G => idtac "MX-LEFT" G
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
(*      (           ): mx_run split into its run (mx_open, assertions open) and its post (mx_post, word for word) *)
Local Ltac mx_open dirs rds m regs cnt bt R HR Hfr Hms :=
  symexF_open s6a_segs itC2 60%nat dirs rds
    [(19, EVar 32%nat); (23, EVar 33%nat); (20, ELit 2147450880)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^15); (36%nat, 2^15); (37%nat, 2^15); (38%nat, 2^15);
     (39%nat, 2^15); (40%nat, 2^15); (41%nat, 2^15); (42%nat, 2^15); (43%nat, 2^15); (44%nat, 2^15); (45%nat, 2^15);
     (46%nat, 2^15); (47%nat, 2^15); (48%nat, 2^15); (49%nat, 2^15)] NoRegions
    [pb; F + 32; bt; arr_get cnt 1; arr_get cnt 2; arr_get cnt 3; arr_get cnt 4; arr_get cnt 5; arr_get cnt 6;
     arr_get cnt 7; arr_get cnt 8; arr_get cnt 9; arr_get cnt 10; arr_get cnt 11; arr_get cnt 12; arr_get cnt 13;
     arr_get cnt 14; arr_get cnt 15] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrA.f_inflate_table + 0x1e0)) : word) m s6a_rom) R HR Hfr Hms.
Local Ltac mx_post m regs cnt bt Bc HK' R HR Hfr Hms :=
  try side; try sh_rd; try arr_rd; try symex_read_auto;
  try (match goal with |- context [arr_get cnt ?j] => pose proof (Bc j ltac:(lia)); lia end);
  guards;
  lazymatch goal with
  | |- exists (_ : bvmap 5 word), _ =>
      exists R; split; [exact Hms|]; split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|];
      split; [let A := fresh "A" in symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; first [lia | brc | mlia]|];
      split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; first [lia | brc | mlia]|];
      split; [intros Hc; first [lia | let A := fresh "A" in symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; first [lia | brc | mlia]]|];
      fr_weak Hfr
  | |- ?G => idtac "MX-LEFT" G
  end.

(** MX: +0x1e0 -> +0x2d0 (max >= 2, a4 = max) / +0xc14 (max <= 1); a3 = *bits *)
(*     (4) Qed split (           , proof only): blk_MX's fifteen runs in three lemmas of five, by the max; blk_MX
   itself is unchanged and is proved from them below *)
Lemma blk_MX_hi : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 11 <= find_max_rec cnt 16 15 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x1e0)) : word) m s6a_rom)
              (mkst R (if 2 <=? find_max_rec cnt 16 15 then ((waddr! (AddrA.f_inflate_table + 0x2d0)) : word)
                       else ((waddr! (AddrA.f_inflate_table + 0xc18)) : word)) m s6a_rom)
   /\ KC R /\ getr R 13 = zw bt /\ getr R 12 = zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= find_max_rec cnt 16 15 -> getr R 14 = zw (find_max_rec cnt 16 15))
   /\ (forall r, reg_in r [10; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 15 \/ M = 14 \/ M = 13 \/ M = 12 \/ M = 11) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  destruct Hcases as [E|[E|[E|[E|E]]]].
  - rewrite E in *; zspec; mx_open [false; false] [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat)] m regs cnt bt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
  - rewrite E in *; zspec; mx_open [false; true; false] [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat)] m regs cnt bt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
  - rewrite E in *; zspec; mx_open [false; true; true; false] [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat);
        RVal (EVar 47%nat)] m regs cnt bt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
  - rewrite E in *; zspec; mx_open [false; true; true; true; false] [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat);
        RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat)] m regs cnt bt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
  - rewrite E in *; zspec; mx_open [false; true; true; true; true; false] [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat);
        RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat); RVal (EVar 45%nat)] m regs cnt bt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_mid : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> 6 <= find_max_rec cnt 16 15 <= 10 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x1e0)) : word) m s6a_rom)
              (mkst R (if 2 <=? find_max_rec cnt 16 15 then ((waddr! (AddrA.f_inflate_table + 0x2d0)) : word)
                       else ((waddr! (AddrA.f_inflate_table + 0xc18)) : word)) m s6a_rom)
   /\ KC R /\ getr R 13 = zw bt /\ getr R 12 = zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= find_max_rec cnt 16 15 -> getr R 14 = zw (find_max_rec cnt 16 15))
   /\ (forall r, reg_in r [10; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 10 \/ M = 9 \/ M = 8 \/ M = 7 \/ M = 6) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  destruct Hcases as [E|[E|[E|[E|E]]]].
  - rewrite E in *; zspec; mx_open [false; true; true; true; true; true; false] [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat);
        RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat); RVal (EVar 45%nat); RVal (EVar 44%nat)] m regs cnt bt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
  - rewrite E in *; zspec; mx_open [false; true; true; true; true; true; true; false] [RVal (ELit 0); RVal (EVar 49%nat);
        RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat); RVal (EVar 45%nat);
        RVal (EVar 44%nat); RVal (EVar 43%nat)] m regs cnt bt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
  - rewrite E in *; zspec; mx_open [false; true; true; true; true; true; true; true; false] [RVal (ELit 0); RVal (EVar 49%nat);
        RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat); RVal (EVar 45%nat);
        RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat)] m regs cnt bt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
  - rewrite E in *; zspec; mx_open [false; true; true; true; true; true; true; true; true; false] [RVal (ELit 0); RVal (EVar 49%nat);
        RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat); RVal (EVar 45%nat);
        RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat); RVal (EVar 41%nat)] m regs cnt bt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
  - rewrite E in *; zspec; mx_open [false; true; true; true; true; true; true; true; true; true; false] [RVal (ELit 0);
        RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat);
        RVal (EVar 45%nat); RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat); RVal (EVar 41%nat);
        RVal (EVar 40%nat)] m regs cnt bt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX_lo : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 -> find_max_rec cnt 16 15 <= 5 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x1e0)) : word) m s6a_rom)
              (mkst R (if 2 <=? find_max_rec cnt 16 15 then ((waddr! (AddrA.f_inflate_table + 0x2d0)) : word)
                       else ((waddr! (AddrA.f_inflate_table + 0xc18)) : word)) m s6a_rom)
   /\ KC R /\ getr R 13 = zw bt /\ getr R 12 = zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= find_max_rec cnt 16 15 -> getr R 14 = zw (find_max_rec cnt 16 15))
   /\ (forall r, reg_in r [10; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt Hrng.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & Cn & Cb & _).
  destruct (find_max_rec_spec cnt 16 15 ltac:(lia) ltac:(lia)) as (HM0 & HMnz & HMz).
  remember (find_max_rec cnt 16 15) as M eqn:EM. cbv zeta in HM0, HMnz, HMz.
  pose proof HK as HK'. kcb_destr HK.
  assert (Hcases : M = 5 \/ M = 4 \/ M = 3 \/ M = 2 \/ M <= 1) by lia.
  assert (Zall : forall j, M < j <= 15 -> arr_get cnt j = 0) by exact HMz.
  pose proof (Zall 15) as Z15. pose proof (Zall 14) as Z14. pose proof (Zall 13) as Z13. pose proof (Zall 12) as Z12.
  pose proof (Zall 11) as Z11. pose proof (Zall 10) as Z10. pose proof (Zall 9) as Z9. pose proof (Zall 8) as Z8.
  pose proof (Zall 7) as Z7. pose proof (Zall 6) as Z6. pose proof (Zall 5) as Z5. pose proof (Zall 4) as Z4.
  pose proof (Zall 3) as Z3. pose proof (Zall 2) as Z2. clear Zall HMz.
  destruct Hcases as [E|[E|[E|[E|E]]]].
  - rewrite E in *; zspec; mx_open [false; true; true; true; true; true; true; true; true; true; true; false] [RVal (ELit 0);
        RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat);
        RVal (EVar 45%nat); RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat); RVal (EVar 41%nat);
        RVal (EVar 40%nat); RVal (EVar 39%nat)] m regs cnt bt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
  - rewrite E in *; zspec; mx_open [false; true; true; true; true; true; true; true; true; true; true; true; false] [RVal (ELit 0);
        RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat);
        RVal (EVar 45%nat); RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat); RVal (EVar 41%nat);
        RVal (EVar 40%nat); RVal (EVar 39%nat); RVal (EVar 38%nat)] m regs cnt bt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
  - rewrite E in *; zspec; mx_open [false; true; true; true; true; true; true; true; true; true; true; true; true; false] [RVal (ELit 0);
        RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat); RVal (EVar 46%nat);
        RVal (EVar 45%nat); RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat); RVal (EVar 41%nat);
        RVal (EVar 40%nat); RVal (EVar 39%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)] m regs cnt bt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
  - rewrite E in *; zspec; mx_open [false; true; true; true; true; true; true; true; true; true; true; true; true; true; false] [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat);
         RVal (EVar 46%nat); RVal (EVar 45%nat); RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat);
         RVal (EVar 41%nat); RVal (EVar 40%nat); RVal (EVar 39%nat); RVal (EVar 38%nat); RVal (EVar 37%nat);
         RVal (EVar 36%nat)] m regs cnt bt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
  - zspec; replace (2 <=? M) with false by (symmetry; apply Z.leb_gt; lia);
      mx_open [false; true; true; true; true; true; true; true; true; true; true; true; true; true; true] [RVal (ELit 0); RVal (EVar 49%nat); RVal (EVar 34%nat); RVal (EVar 48%nat); RVal (EVar 47%nat);
         RVal (EVar 46%nat); RVal (EVar 45%nat); RVal (EVar 44%nat); RVal (EVar 43%nat); RVal (EVar 42%nat);
         RVal (EVar 41%nat); RVal (EVar 40%nat); RVal (EVar 39%nat); RVal (EVar 38%nat); RVal (EVar 37%nat);
         RVal (EVar 36%nat)] m regs cnt bt R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: mx_post m regs cnt bt Bc HK' R HR Hfr Hms.
Qed.
Lemma blk_MX : forall m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 1 <= bt <= 15 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x1e0)) : word) m s6a_rom)
              (mkst R (if 2 <=? find_max_rec cnt 16 15 then ((waddr! (AddrA.f_inflate_table + 0x2d0)) : word)
                       else ((waddr! (AddrA.f_inflate_table + 0xc18)) : word)) m s6a_rom)
   /\ KC R /\ getr R 13 = zw bt /\ getr R 12 = zw (pb / 2 ^ 3 + 2147450880)
   /\ (2 <= find_max_rec cnt 16 15 -> getr R 14 = zw (find_max_rec cnt 16 15))
   /\ (forall r, reg_in r [10; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros m cnt wk tb nxt bt SV regs HK HM Hbt.
  destruct (Z_lt_le_dec (find_max_rec cnt 16 15) 6) as [Hm|Hm].
  - exact (blk_MX_lo m cnt wk tb nxt bt SV regs HK HM Hbt ltac:(lia)).
  - destruct (Z_lt_le_dec (find_max_rec cnt 16 15) 11) as [Hm'|Hm'].
    + exact (blk_MX_mid m cnt wk tb nxt bt SV regs HK HM Hbt ltac:(lia)).
    + exact (blk_MX_hi m cnt wk tb nxt bt SV regs HK HM Hbt Hm').
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
