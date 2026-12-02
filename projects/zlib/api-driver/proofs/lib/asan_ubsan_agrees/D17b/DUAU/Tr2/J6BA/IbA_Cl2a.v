



(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                CODELENS after the decode on the dsl ASan
   image. Decoded (+0xeb0, a1 = the entry's address, s3 = here.bits): here.val's shadow byte, here.val; below 16 the
   literal (+0xed0): have from S + 156 (shadow byte through s6), have + 1 stored, lens[have]'s shadow byte, DROPBITS
   (s3), lens[have] = val, s3 = S + 148 from frame 232, and the loop's check (+0x11c4): the shadow bytes of have / nlen /
   ndist (s6, the arm temps FA + 384 / 72), have, nlen (s3), ndist (frame 216); have < nlen + ndist back to the body
   +0xd64, else the loop's end +0xc60. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(** BOTH (b3), NEW: the decoded entry's fields out of the registers the both decode leaves (image-free; after
    J6B/IbA_Cl2 and J6U/InflDec6, which the both layer does not cite) *)
Lemma cl_lo16_bits : forall v, 0 <= v -> (v mod 2 ^ 16) / 2 ^ 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits v.
Proof.
  intros v Hv. rewrite code_bits_eq. change 256 with (2 ^ 8).
  apply Z.bits_inj'. intros n Hn. rewrite Z.div_pow2_bits by lia.
  destruct (Z_lt_le_dec n 8) as [L|G].
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.mod_pow2_bits_low by lia. rewrite Z.div_pow2_bits by lia.
    reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma cl_val16_top : forall v, 0 <= v < 2 ^ 32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val v < 16 -> v / 2 ^ 20 = 0.
Proof.
  intros v Hv H. rewrite code_val_eq in H.
  rewrite Z.mod_small in H by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  change (2 ^ 20) with (65536 * 16). rewrite <- Z.div_div by lia. apply Z.div_small.
  split; [apply Z.div_pos; lia | lia].
Qed.

Lemma cl_val_top : forall v, 0 <= v < 2 ^ 32 -> v / 2 ^ 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val v.
Proof.
  intros v Hv. rewrite code_val_eq. change (2 ^ 16) with 65536. symmetry. apply Z.mod_small.
  split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

Lemma cl_srl_mod : forall a b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zalu ALU_SRL a b = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zalu ALU_SRL a (b mod 2 ^ 6).
Proof. intros a b. unfold zalu. rewrite !zw_srl. change (2 ^ 6) with 64. rewrite Z.mod_mod by lia. reflexivity. Qed.

Lemma cl_bits6 : forall v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits v < 64 -> (v / 2 ^ 8) mod 2 ^ 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits v.
Proof.
  intros v H. rewrite code_bits_eq in H. rewrite code_bits_eq. change (2 ^ 8) with 256. change (2 ^ 6) with 64.
  Z.to_euclidean_division_equations. lia.
Qed.

Lemma cl_srl_here : forall h v, 0 <= h < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits v < 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zalu ALU_SRL h (v / 2 ^ 8) = h / 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits v.
Proof.
  intros h v Hh Hb. rewrite cl_srl_mod, cl_bits6 by exact Hb. pose proof (code_bits_range v).
  apply zalu_srl_small; lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac refold :=
  try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end);
  try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
         replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end).

(* the loop's check and its end (BOTH) *)
Definition cl_J : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x1354)).
Definition cl_E : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0xce4)).
Definition clJ_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [cl_J] [].
Definition clLE_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab6a.tab_L; cl_E] [].

(** here.val < 16 (BOTH: from + 0xf60 with here in a2, here >> 8 in s6, here.bits in s4): have's shadow byte through
    t4, have's cell through frame 416, have + 1 stored, lens[have]'s shadow byte (lens from frame 432, behind the
    UBSan checks), DROPBITS(here.bits), lens[have] = val; t0 / t1 / t2 = &have / &nlen / &ndist; to the check *)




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

Local Ltac obF_sc_A := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac obF_sc_B := symex_cbn; symex_auto.
Local Ltac obF_acc_A := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac obF_acc_B := cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obF_vb_A := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac obF_vb_B := try exact I; symex_auto.
Local Ltac obF_fb_A := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac obF_fb_B := try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok_A := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac obF_sok_B := try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end; try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_pins_A := cbn [pins_ok]; repeat match goal with | |- context [reg_of_nat (Z.to_nat ?z)] => let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in change (reg_of_nat (Z.to_nat z)) with n end; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac obF_pins_B := try exact I; symex_auto.
Lemma cl_lit : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S FN hold bits hv c : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (c / 2 ^ 8) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits c) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 <= c < 2 ^ 32 -> 0 <= hold < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits c <= bits -> bits < 64 ->
  0 <= hv < 316 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val c < 16 ->
  (S + 7176 <= FA \/ FA + 504 <= S) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA FN -> 504 <= FN ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 156) 4 hv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 416) 8 (S + 156) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 432) 8 (S + 168) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 424) 8 (2 ^ 64 - (S + 168) - 1) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 232) 8 (S + 148) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 192) 8 (S + 152) ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 808 -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_C) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cl_J) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 156)) (Z_to_le_bytes 4 (hv + 1)))
                                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + hv * 2 ^ 1)) (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val c))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits c) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits c)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 156) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 148) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 152)
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 12; 13; 14; 21; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof using.
  intros RNG M R FA S FN hold bits hv c H9 H24 H12 H22 H20 H29 H26 H18 HFA HS HSa Hc Hh Hb Hb64 Hhv Hv DS AmS AmF HFN Zs
         Chv C416 C432 C424 C232 C192 WS WL FpF FpS FpSs.
  unfold cl_C, cl_J. unfold SHB in H24.
  pose proof (shadow_of_range (S + 156) ltac:(lia)) as R140.
  pose proof (shadow_of_range (S + 168 + hv * 2 ^ 1) ltac:(lia)) as RL.
  rewrite shadow_of_div in R140, RL. unfold SHB in R140, RL.
  pose proof (code_val_range c) as Rv. pose proof (code_bits_range c) as Rb.
  pose proof (cl_val16_top c Hc Hv) as Hv20.
  assert (Srl : zalu ALU_SRL hold (c / 2 ^ 8) = hold / 2 ^ code_bits c) by (apply cl_srl_here; lia).
  pose proof (cl_lo16_bits c ltac:(lia)) as Lb.
  pose proof (cl_val_top c Hc) as Ev.
  symexF_open s6a_segs clJ_C 60%nat [false; true; false; true; true; false]
    [RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0);
     RVal (EVar 42%nat); RVal (EVar 43%nat)]
    [(9, EVar 32%nat); (23, ELit 2147450880); (12, EVar 33%nat); (22, EShr (EVar 33%nat) 8); (20, EVar 34%nat);
     (29, EVar 35%nat); (25, EVar 36%nat); (21, EVar 37%nat)]
    [(32%nat, 2^59); (33%nat, 2^32); (34%nat, 64); (35%nat, 2^60); (36%nat, 2^64); (37%nat, 64); (38%nat, 2^48);
     (39%nat, 316); (40%nat, 2^64); (41%nat, 2^48); (42%nat, 2^48); (43%nat, 2^48)]
    NoRegions [FA; c; code_bits c; (S + 156) / 2 ^ 3 + 2147450880; hold; bits; S + 156; hv; 2 ^ 64 - (S + 168) - 1;
               S + 168; S + 148; S + 152] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xf60))) M s6a_rom) R' HR Hfr Hms.
  6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
  16: try obF_acc_B.
  15: try obF_acc_B.
  14: try obF_acc_B.
  13: try obF_acc_B.
  12: try obF_acc_B.
  11: try obF_acc_B.
  10: try obF_acc_B.
  9: try obF_acc_B.
  8: try obF_acc_B.
  7: try obF_acc_B.
  6: try obF_acc_B.
  5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok_A end).
  12: try obF_sok_B.
  11: try obF_sok_B.
  10: try obF_sok_B.
  9: try obF_sok_B.
  8: try obF_sok_B.
  7: try obF_sok_B.
  6: try obF_sok_B.
  5: try obF_sok_B.
  4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
  3: try (lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
  27: try obF_vb_B.
  26: try obF_vb_B.
  25: try obF_vb_B.
  24: try obF_vb_B.
  23: try obF_vb_B.
  22: try obF_vb_B.
  21: try obF_vb_B.
  20: try obF_vb_B.
  19: try obF_vb_B.
  18: try obF_vb_B.
  17: try obF_vb_B.
  16: try obF_vb_B.
  15: try obF_vb_B.
  14: try obF_vb_B.
  13: try obF_vb_B.
  12: try obF_vb_B.
  11: try obF_vb_B.
  10: try obF_vb_B.
  9: try obF_vb_B.
  8: try obF_vb_B.
  7: try obF_vb_B.
  6: try obF_vb_B.
  5: try obF_vb_B.
  4: try obF_vb_B.
  3: try obF_vb_B.
  2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
  1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
  17: try obF_sc_B.
  16: try obF_sc_B.
  15: try obF_sc_B.
  14: try obF_sc_B.
  13: try obF_sc_B.
  12: try obF_sc_B.
  11: try obF_sc_B.
  10: try obF_sc_B.
  9: try obF_sc_B.
  8: try obF_sc_B.
  7: try obF_sc_B.
  6: try obF_sc_B.
  5: try obF_sc_B.
  4: try obF_sc_B.
  3: try obF_sc_B.
  2: try obF_sc_B.
  1: try obF_sc_B.
  all: refold.
  all: try sh_rd.
  all: try sh_sep.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LIT" G end.
  rewrite ?Ev in Hms.
  exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-LIT" T end; fail]|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [rewrite Srl; reflexivity | match goal with |- ?G => idtac "G25-LIT" G end; fail]|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [f_equal; rewrite ?Lb; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-LIT" G end; fail]|].
  split; [symex_reg HR (5%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G5-LIT" G end; fail]|].
  split; [symex_reg HR (6%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G6-LIT" G end; fail]|].
  split; [symex_reg HR (7%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G7-LIT" G end; fail]|].
  fr_done Hfr.
Qed.

(** the loop's check: have < nlen + ndist back to the body, else the end *)
Section Chk.
  (* BOTH (b3): t4 = have's shadow address; t0 / t1 / t2 = &have / &nlen / &ndist (every path to the check sets
     them); nlen's and ndist's shadow addresses from frames 88 / 56; the end runs on through mode's shadow byte
     (frame 384 holds its address) *)
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S FN hv nlen ndist : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H22 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880).
  Hypothesis H5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 156).
  Hypothesis H6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 148).
  Hypothesis H7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 152).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hhv : 0 <= hv <= 316.
  Hypothesis Hn : 257 <= nlen <= 286.
  Hypothesis Hd : 1 <= ndist <= 30.
  Hypothesis DS : S + 7176 <= FA \/ FA + 504 <= S.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA FN.
  Hypothesis HFN : 504 <= FN.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C88 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 88) 8 ((S + 148) / 2 ^ 3 + 2147450880).
  Hypothesis C56 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 56) 8 ((S + 152) / 2 ^ 3 + 2147450880).
  Hypothesis C360 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 384) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)).
  Hypothesis Chv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 156) 4 hv.
  Hypothesis Cn : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 148) 4 nlen.
  Hypothesis Cd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 152) 4 ndist.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 148) ltac:(lia)) as R132; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 152) ltac:(lia)) as R136;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 156) ltac:(lia)) as R140;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R132, R136, R140; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R132, R136, R140.

  Lemma cl_jloop : hv < nlen + ndist ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cl_J) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab6a.tab_L) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using C56 C88 Cd Chv Cn FpF FpS FpSs H22 H5 H6 H7 H9 HFA HS HSa Hd Hhv Hn Zs.
    intros Hlt. pre. unfold cl_J, tab_L.
    symexF_open s6a_segs clLE_C 40%nat [false; false; false; true]
      [RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0);
       RVal (EVar 40%nat); RVal (EVar 41%nat)]
      [(9, EVar 32%nat); (29, EVar 33%nat); (5, EVar 34%nat); (6, EVar 35%nat); (7, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 2^60); (38%nat, 317);
       (39%nat, 2^60); (40%nat, 287); (41%nat, 31)]
      NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; S + 156; S + 148; S + 152; (S + 148) / 2 ^ 3 + 2147450880; hv;
                 (S + 152) / 2 ^ 3 + 2147450880; nlen; ndist] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1354))) M s6a_rom) R' HR Hfr Hms.
    6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
    13: try obF_acc_B.
    12: try obF_acc_B.
    11: try obF_acc_B.
    10: try obF_acc_B.
    9: try obF_acc_B.
    8: try obF_acc_B.
    7: try obF_acc_B.
    6: try obF_acc_B.
    5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok_A end).
    12: try obF_sok_B.
    11: try obF_sok_B.
    10: try obF_sok_B.
    9: try obF_sok_B.
    8: try obF_sok_B.
    7: try obF_sok_B.
    6: try obF_sok_B.
    5: try obF_sok_B.
    4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
    3: try (lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
    23: try obF_vb_B.
    22: try obF_vb_B.
    21: try obF_vb_B.
    20: try obF_vb_B.
    19: try obF_vb_B.
    18: try obF_vb_B.
    17: try obF_vb_B.
    16: try obF_vb_B.
    15: try obF_vb_B.
    14: try obF_vb_B.
    13: try obF_vb_B.
    12: try obF_vb_B.
    11: try obF_vb_B.
    10: try obF_vb_B.
    9: try obF_vb_B.
    8: try obF_vb_B.
    7: try obF_vb_B.
    6: try obF_vb_B.
    5: try obF_vb_B.
    4: try obF_vb_B.
    3: try obF_vb_B.
    2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
    1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
    12: try obF_sc_B.
    11: try obF_sc_B.
    10: try obF_sc_B.
    9: try obF_sc_B.
    8: try obF_sc_B.
    7: try obF_sc_B.
    6: try obF_sc_B.
    5: try obF_sc_B.
    4: try obF_sc_B.
    3: try obF_sc_B.
    2: try obF_sc_B.
    1: try obF_sc_B.
    all: try sh_rd.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-JL" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-JL" T end; fail]| fr_done Hfr].
  Qed.

  Lemma cl_jend : nlen + ndist <= hv ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cl_J) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cl_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using C360 C56 C88 Cd Chv Cn FpF FpS FpSs H22 H5 H6 H7 H9 HFA HS HSa Hd Hhv Hn Zs.
    intros Hge. pre. unfold cl_J, cl_E.
    pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. rewrite shadow_of_div in R8, C360. unfold SHB in R8.
    symexF_open s6a_segs clLE_C 40%nat [false; false; false; false; true]
      [RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0);
       RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (29, EVar 33%nat); (5, EVar 34%nat); (6, EVar 35%nat); (7, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 2^60); (38%nat, 317);
       (39%nat, 2^60); (40%nat, 287); (41%nat, 31); (42%nat, 2^60)]
      NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; S + 156; S + 148; S + 152; (S + 148) / 2 ^ 3 + 2147450880; hv;
                 (S + 152) / 2 ^ 3 + 2147450880; nlen; ndist; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1354))) M s6a_rom) R' HR Hfr Hms.
    6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc_A end).
    15: try obF_acc_B.
    14: try obF_acc_B.
    13: try obF_acc_B.
    12: try obF_acc_B.
    11: try obF_acc_B.
    10: try obF_acc_B.
    9: try obF_acc_B.
    8: try obF_acc_B.
    7: try obF_acc_B.
    6: try obF_acc_B.
    5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok_A end).
    13: try obF_sok_B.
    12: try obF_sok_B.
    11: try obF_sok_B.
    10: try obF_sok_B.
    9: try obF_sok_B.
    8: try obF_sok_B.
    7: try obF_sok_B.
    6: try obF_sok_B.
    5: try obF_sok_B.
    4: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
    3: try (lazymatch goal with |- vb_goals _ _ => obF_vb_A end).
    25: try obF_vb_B.
    24: try obF_vb_B.
    23: try obF_vb_B.
    22: try obF_vb_B.
    21: try obF_vb_B.
    20: try obF_vb_B.
    19: try obF_vb_B.
    18: try obF_vb_B.
    17: try obF_vb_B.
    16: try obF_vb_B.
    15: try obF_vb_B.
    14: try obF_vb_B.
    13: try obF_vb_B.
    12: try obF_vb_B.
    11: try obF_vb_B.
    10: try obF_vb_B.
    9: try obF_vb_B.
    8: try obF_vb_B.
    7: try obF_vb_B.
    6: try obF_vb_B.
    5: try obF_vb_B.
    4: try obF_vb_B.
    3: try obF_vb_B.
    2: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
    1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc_A end).
    15: try obF_sc_B.
    14: try obF_sc_B.
    13: try obF_sc_B.
    12: try obF_sc_B.
    11: try obF_sc_B.
    10: try obF_sc_B.
    9: try obF_sc_B.
    8: try obF_sc_B.
    7: try obF_sc_B.
    6: try obF_sc_B.
    5: try obF_sc_B.
    4: try obF_sc_B.
    3: try obF_sc_B.
    2: try obF_sc_B.
    1: try obF_sc_B.
    all: try sh_rd.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-JE" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-JE" T end; fail]| fr_done Hfr].
  Qed.
End Chk.
End FXG.
