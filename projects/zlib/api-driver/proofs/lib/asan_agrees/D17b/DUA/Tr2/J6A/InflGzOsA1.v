(*            (shared C5               , rules               ):                              ,                 11-15 text                       (     donor: the UNREPLAYED copy                                                            , md5                                 ,                                 row; statements equal to the       11-15 text's by that table and by name with                            ; a tactic text only: every proof rebuilt on r2 from zero over      ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzOsA1.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): OS over the relation, part 1: the walks of OS's code (S17 listing
   h2/infl-A17.off), no record:
   - ios_skip / ios_head: the arm (+0x668), bits > 15 on to +0x670, else the NEEDBITS loop's entry (+0x95c: a1 = a3 =
     next, a4 = bits) to its head (+0x968);
   - ios_step_h / ios_step_e: one byte at the head, back to it (old bits <= 7) or on to +0x670; ios_dry: have = 0, to
     the leave entry (+0x4998: s5 := a3), ios_leave: on to inf_leave (+0x4c04);
   - ios_t0: +0x670 with head = NULL (the head cell's shadow, the head) to +0x6c8;
   - ios_hc_off / ios_hc_w0 / ios_hc_on: +0x6c8, the header crc test (byte 1 of flags & 2, i.e. flags & 0x200, then
     wrap & 4) to +0x784, or to crc32(check, hbuf, 2) (frame 16 := ra, hbuf := hold's two bytes, ra := +0x750);
   - ios_hc_ret: crc32's return (+0x750), check := it, the reloads, to +0x784;
   - ios_mode_n / ios_mode_p: +0x784, mode := EXLEN (slot 488 - 25), hold := 0, bits := 0, a2 := flags, into EXLEN's
     code at +0xaa8 (FEXTRA clear) or +0x1098 (set).
   zlib 1.4 (mmap-port           , against t1/mg-asan14-inflate.dis): bits > 15 and the loop's exit stop at +0x674
   (ios_X), the `ld a1, 504(s1)` that starts the head test: ios_t0 reads frame 504 = (S + 56) >> 3 (the 1.3.1 text
   had x22); CRC2 saves nothing in frame 16: s7 := &check, s4 := its shadow address, s6 := t4 (left), ra links the
   call, and the return's reloads end `mv t4, s6`; the mode tail goes to EXLEN's +0xa8c / +0x1078. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
(*      (           ): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
   left open (first branch idtac) and closed by their own sentences `6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb.
   2: sfo_pins. 1: sfo_sc.` (the branch tactics word for word), so no ENGINE sentence is over the      gate. *)
Local Ltac sfo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sfo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sfo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sfo_acc_e := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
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

Definition ios_A : Z := (addr! (AddrA.f_inflate + 0x66c)).
Definition ios_X : Z := (addr! (AddrA.f_inflate + 0x674)).
Definition ios_H : Z := (addr! (AddrA.f_inflate + 0x94c)).
Definition ios_V : Z := (addr! (AddrA.f_inflate + 0x4890)).
Definition ios_C : Z := (addr! (AddrA.f_inflate + 0x6d0)).
Definition ios_F : Z := (addr! (AddrA.f_inflate + 0x778)).
Definition ios_K : Z := (addr! (AddrA.f_inflate + 0x74c)).
Definition iosX_C : cfg := CFG [] [] [] [ios_X] [].
Definition iosH_C : cfg := CFG [] [] [] [ios_H] [].
Definition iosV_C : cfg := CFG [] [] [] [ios_V] [].
Definition iosC_C : cfg := CFG [] [] [] [ios_C] [].
Definition iosF_C : cfg := CFG [] [] [] [ios_F] [].
Definition iosCRC_C : cfg := CFG [] [] [] [AddrA.f_crc32] [].
Definition iosN_C : cfg := CFG [] [] [] [iex_N] [].
Definition iosP_C : cfg := CFG [] [] [] [iex_P] [].

(** byte 1 of a 4-byte cell *)
Lemma cell_byte1 : forall (M : word -> option byte) a x, cell s6a_segs M a 4 x -> cell s6a_segs M (a + 1) 1 (x / 2 ^ 8).
Proof.
  intros M a x Cx. unfold cell in *.
  change (a + 1) with (a + Z.of_nat 1). rewrite zw_add_nat.
  pose proof (rdn_sub s6a_segs 1 4 (zw a) M _ 1 Cx ltac:(lia)) as R1.
  rewrite skipn_Z_to_le_bytes, firstn_Z_to_le_bytes in R1 by lia. exact R1.
Qed.

(** a single-bit mask *)
Lemma land_pow2_0 : forall x k, 0 <= k -> (Z.land x (2 ^ k) = 0 <-> Z.testbit x k = false).
Proof.
  intros x k Hk. split; intros H.
  - pose proof (Z.land_spec x (2 ^ k) k) as E. rewrite H, Z.bits_0, Z.pow2_bits_eqb, Z.eqb_refl, andb_true_r in E
      by lia.
    symmetry. exact E.
  - apply Z.bits_inj_0. intros n. rewrite Z.land_spec.
    destruct (Z.eq_dec n k) as [->|Hn]; [rewrite H; reflexivity|].
    destruct (Z_lt_le_dec n 0) as [Hn0|Hn0]; [rewrite Z.testbit_neg_r by lia; reflexivity|].
    rewrite Z.pow2_bits_eqb by lia. rewrite (proj2 (Z.eqb_neq k n) ltac:(lia)). apply andb_false_r.
Qed.

(** flags & 0x200 read as byte 1 of flags, & 2 *)
Lemma fb_512 : forall fl, Z.land ((fl / 2 ^ 8) mod 2 ^ 8) 2 = 0 <-> Z.land fl 512 = 0.
Proof.
  intros fl.
  rewrite (land_pow2_0 _ 1 ltac:(lia)), (land_pow2_0 fl 9 ltac:(lia)).
  rewrite Z.mod_pow2_bits_low by lia. rewrite Z.div_pow2_bits by lia. reflexivity.
Qed.

(** +0x668: bits > 15 *)
Lemma ios_skip : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (bits : Z),
  getr R 19 = zw bits -> 16 <= bits < 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ios_A) M s6a_rom) (mkst R' (zw ios_X) M s6a_rom)
    /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R bits H19 Hb. unfold ios_A, ios_X.
  symexF s6a_segs iosX_C 10%nat [false] (@nil (option expr)) [(19, EVar 32%nat)] [(32%nat, 64)]
    NoRegions [bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x66c))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSSK" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OSSK" T end; fail]|].
  fr_done Hfr.
Qed.

(** +0x668: bits <= 15, to the loop's head with a1 = a3 = next, a4 = bits *)
Lemma ios_head : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (bits x : Z),
  getr R 19 = zw bits -> getr R 26 = zw x -> 0 <= bits <= 15 -> 0 <= x < 2 ^ 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ios_A) M s6a_rom) (mkst R' (zw ios_H) M s6a_rom)
    /\ getr R' 11 = zw x /\ getr R' 13 = zw x /\ getr R' 14 = zw bits
    /\ (forall q, reg_in q [11; 13; 14]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R bits x H19 H21 Hb Hx. unfold ios_A, ios_H.
  symexF s6a_segs iosH_C 10%nat [true] (@nil (option expr)) [(19, EVar 32%nat); (26, EVar 33%nat)]
    [(32%nat, 16); (33%nat, 2^64)]
    NoRegions [bits; x] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x66c))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSHD" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OSHD" T end; fail]|].
  split; [rg HR (11%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (13%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
  fr_done Hfr.
Qed.

(** have = 0 at the head: to the leave entry (+0x4998) *)
Lemma ios_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 27 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ios_H) M s6a_rom) (mkst R' (zw ios_V) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R H24. unfold ios_H, ios_V.
  symexF s6a_segs iosV_C 10%nat [false] (@nil (option expr)) [(27, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x94c))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSDRY" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. apply Hfr. reflexivity.
Qed.

(** OS's NEEDBITS leave (+0x4998): s5 := a3, then InflGzHdA1.ihd_leave's code to inf_leave (+0x4c04) *)
Section Tail.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP rt : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hrt : 0 <= rt < 2 ^ 64.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 rt.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Lemma ios_leave : forall x, getr R 13 = zw x -> 0 <= x < 2 ^ 64 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ios_V) M s6a_rom)
                 (mkst R' (zw (addr! (AddrA.f_inflate + 0x4b5c))) M s6a_rom)
      /\ getr R' 26 = zw x /\ getr R' 23 = zw rt
      /\ (forall q, reg_in q [11; 26; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros x H13 Hx. unfold SHB in H25. pose proof AmZ as AmZ'.
    pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24. rewrite shadow_of_div in R24. unfold SHB in R24.
    unfold ios_V.
    symexF s6a_segs (CFG [] [] [] [(addr! (AddrA.f_inflate + 0x4b5c))] []) 20%nat [true]
      [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (13, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^60)]
      NoRegions [FA; x; rt; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4890))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSLV" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OSLV" T end; fail]|].
    split; [let A := fresh "A" in symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
    split; [let A := fresh "A" in symex_reg HR (23%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.
End Tail.

(** a trip: next x lies in an input range [P, P + L) with shz shadow; from the head (have <> 0) *)
Section Trip.
  Variables (M : word -> option byte) (R : bvmap 5 word) (x hold bits have b P L : Z).
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H13 : getr R 13 = zw x.
  Hypothesis H14 : getr R 14 = zw bits.
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 15.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Variable RNG : footprint.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (ia_shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx; unfold SHB in Rx;
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bits 15 ltac:(lia) ltac:(lia)) as P15.

  Local Ltac post HR Hfr :=
    split; [rg HR (20%bv : reg) ltac:(first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                             | match goal with |- ?G => idtac "G26" G end; fail])|];
    split; [rg HR (19%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (14%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (27%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (26%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (11%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (13%bv : reg) ltac:(f_equal; lia)| fr_done Hfr].

  (** old bits <= 7: back to the head *)
  Lemma ios_step_h : bits <= 7 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ios_H) M s6a_rom) (mkst R' (zw ios_H) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 14 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 13 = zw (x + 1)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb7. pre. unfold ios_H.
    pose proof (Z.pow_le_mono_r 2 bits 7 ltac:(lia) ltac:(lia)) as P7.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs iosH_C 30%nat [true; false; true] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^7); (34%nat, 8); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x94c))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSSTH0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OSH0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs iosH_C 30%nat [true; true; true; true] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^7); (34%nat, 8); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x94c))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSSTH1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OSH1" T end; fail]|].
      post HR Hfr.
  Qed.

  (** old bits >= 8: on past the loop to +0x670 *)
  Lemma ios_step_e : 8 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ios_H) M s6a_rom) (mkst R' (zw ios_X) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 14 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 13 = zw (x + 1)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb8. pre. unfold ios_H, ios_X.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs iosX_C 30%nat [true; false; false] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^15); (34%nat, 16); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x94c))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSSTE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OSE0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs iosX_C 30%nat [true; true; true; false] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^15); (34%nat, 16); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x94c))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSSTE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OSE1" T end; fail]|].
      post HR Hfr.
  Qed.
End Trip.

(** +0x674 with head = NULL: frame 504 = (S + 56) >> 3, the head cell's shadow, the head, to +0x6d0 *)
Section T0.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H31 : getr R 7 = zw (S + 56).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C504 : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma ios_t0 : cell s6a_segs M (S + 56) 8 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ios_X) M s6a_rom) (mkst R' (zw ios_C) M s6a_rom)
      /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H31 HFA HS HSa AmS Zs C504 FpF FpS FpSs.
    intros C48. unfold SHB in H25. pose proof AmS as AmS'.
    pose proof (ia_shadow_of_range (S + 56) ltac:(lia)) as R48. rewrite shadow_of_div in R48. unfold SHB in R48.
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 45) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
    unfold ios_X, ios_C.
    symexF s6a_segs iosC_C 10%nat [true; true] [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (7, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^45)]
      NoRegions [FA; S + 56; (S + 56) / 2 ^ 3] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x674))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OST0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OST0" T end; fail]|].
    fr_done Hfr.
  Qed.
End T0.

(** +0x6c8: the header crc test; s3 := the flags cell's shadow address *)
Section Hc.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S fb wrap : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H29 : getr R 28 = zw (S + 28).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hfb : 0 <= fb < 256.
  Hypothesis Hw : 0 <= wrap < 8.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Cfb : cell s6a_segs M (S + 28 + 1) 1 fb.
  Hypothesis C400 : cell s6a_segs M (FA + 384) 8 (S + 16).
  Hypothesis Cw : cell s6a_segs M (S + 16) 1 wrap.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 28) ltac:(lia)) as R24;
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16;
    rewrite shadow_of_div in R24, R16; unfold SHB in R24, R16;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB in AmS2;
    assert (D24 : 0 <= (S + 28) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  Lemma ios_hc_off : Z.land fb 2 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ios_C) M s6a_rom) (mkst R' (zw ios_F) M s6a_rom)
      /\ getr R' 19 = zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [11; 19]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hf0. pre. unfold ios_C, ios_F.
    symexF s6a_segs iosF_C 10%nat [true; true] [RVal (ELit 0); RVal (EVar 33%nat)]
      [(28, EVar 32%nat); (21, ELit 2147450880)]
      [(32%nat, 2^48); (33%nat, 256)]
      NoRegions [S + 28; fb] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x6d0))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc. all: try exact Hf0.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSHCOFF" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OSHCOFF" T end; fail]|].
    split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia])|].
    fr_done Hfr.
  Qed.

  Lemma ios_hc_w0 : Z.land fb 2 <> 0 -> Z.land wrap 4 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ios_C) M s6a_rom) (mkst R' (zw ios_F) M s6a_rom)
      /\ getr R' 19 = zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [11; 13; 19]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hf1 Hw0. pre. unfold ios_C, ios_F.
    symexF_open s6a_segs iosF_C 20%nat [true; false; true; true]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (28, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^48); (36%nat, 8)]
      NoRegions [FA; S + 28; fb; S + 16; wrap] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x6d0))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc. all: try exact Hf1. all: try exact Hw0.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSHCW0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OSHCW0" T end; fail]|].
    split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia])|].
    fr_done Hfr.
  Qed.

  (** the header crc on: hbuf := hold's two bytes, s7 := &check, s4 := its shadow address, s6 := t4 (left), the
      call crc32(check, hbuf, 2) (`jal` at +0x748, ra = +0x74c) *)
  Variables (NF hold left ck : Z).
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hl : 0 <= left < 2 ^ 64.
  Hypothesis Hck : 0 <= ck < 2 ^ 64.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis HNFa : NF mod 32 = 0.
  Hypothesis DNS : NF + 64 <= S \/ S + 7176 <= NF.
  Hypothesis DNF : NF + 64 <= FA \/ FA + 640 <= NF.
  Hypothesis C416 : cell s6a_segs M (FA + 392) 8 (S + 40).
  Hypothesis C56 : cell s6a_segs M (FA + 56) 8 (NF + 32).
  Hypothesis Cck : cell s6a_segs M (S + 40) 8 ck.
  Hypothesis WN : forall y : word, NF + 32 <= bv_unsigned y < NF + 34 -> M y <> None.
  Hypothesis FpN : rng RNG NF 64.
  Hypothesis AmN : LayoutA.amem_rng NF 64.

  Lemma ios_hc_on : Z.land fb 2 <> 0 -> Z.land wrap 4 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ios_C) M s6a_rom)
      (mkst R' (zw AddrA.f_crc32)
         (wbytes (wbytes M (zw (NF + 32)) (Z_to_le_bytes 1 hold)) (zw (NF + 33)) (Z_to_le_bytes 1 (hold / 2 ^ 8)))
         s6a_rom)
      /\ getr R' 1 = zw ios_K /\ getr R' 10 = zw ck /\ getr R' 11 = zw (NF + 32) /\ getr R' 12 = zw 2
      /\ getr R' 23 = zw (S + 40) /\ getr R' 20 = zw ((S + 40) / 2 ^ 3 + 2147450880)
      /\ getr R' 22 = zw left /\ getr R' 19 = zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 19; 20; 22; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H29 HFA HFAa HS HSa Hfb Hw DS AmS AmF Zs Cfb C400 Cw FpF FpS FpSs
    H26 H30 Hh Hl Hck HNF HNFa DNS DNF C416 C56 Cck WN FpN AmN.
    intros Hf1 Hw1. pre. pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32.
    rewrite shadow_of_div in R32. unfold SHB in R32. unfold ios_C, ios_K.
    pose proof AmN as AmN'. unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmN'.
    assert (D32 : 0 <= (S + 40) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    symexF_open s6a_segs iosCRC_C 40%nat [true; false; true; false; true]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 39%nat);
       RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (28, EVar 33%nat); (20, EVar 37%nat); (29, EVar 38%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^48); (36%nat, 8); (37%nat, 2^64); (38%nat, 2^64);
       (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^64)]
      NoRegions [FA; S + 28; fb; S + 16; wrap; hold; left; S + 40; NF + 32; ck] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x6d0))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc. all: try exact Hf1. all: try exact Hw1.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSHCON" G end.
    exists R'. split; [symex_pc_lit; replace (NF + 33) with (NF + 32 + 1) by lia;
                       first [exact Hms | match type of Hms with ?T => idtac "HMS-OSHCON" T end; fail]|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|]. split; [rg HR (12%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (20%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia])|].
    split; [rg HR (22%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia])|].
    fr_done Hfr.
  Qed.
End Hc.

(** +0x74c, crc32's return a0 = c1: check := c1, the reloads (t4 := s6), to +0x778 *)
Section HcRet.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S FK c1 left : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H10 : getr R 10 = zw c1.
  Hypothesis H20 : getr R 20 = zw ((S + 40) / 2 ^ 3 + 2147450880).
  Hypothesis H23 : getr R 23 = zw (S + 40).
  Hypothesis H22 : getr R 22 = zw left.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HFK : 0 <= FK < 2 ^ 63.
  Hypothesis Hc1 : 0 <= c1 < 2 ^ 64.
  Hypothesis Hl : 0 <= left < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C424 : cell s6a_segs M (FA + 408) 8 (S + 8).
  Hypothesis C432 : cell s6a_segs M (FA + 416) 8 FK.
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C456 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C472 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis WS : forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma ios_hc_ret :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ios_K) M s6a_rom)
                 (mkst R' (zw ios_F) (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 c1)) s6a_rom)
      /\ getr R' 10 = zw FK /\ getr R' 1 = zw (S + 8)
      /\ getr R' 29 = zw left /\ getr R' 28 = zw (S + 28) /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56)
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 10; 11; 30; 31; 28; 29; 7]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H10 H20 H23 H22 HFA HS HSa HFK Hc1 Hl DS AmS Zs C424 C432 C440 C456 C472 C480 WS
    FpF FpS FpSs.
    unfold SHB in H25. pose proof AmS as AmS'.
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32. rewrite shadow_of_div in R32. unfold SHB in R32.
    pose proof AmS as AmS2. unfold LayoutA.amem_rng, SHB in AmS2.
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (D32 : 0 <= (S + 40) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    unfold ios_K, ios_F.
    symexF_open s6a_segs iosF_C 30%nat [true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 38%nat); RVal (EVar 35%nat);
       RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 39%nat); (20, EVar 40%nat); (23, EVar 41%nat);
       (22, EVar 42%nat)]
      [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 2^48);
       (38%nat, 2^60); (39%nat, 2^64); (40%nat, 2^60); (41%nat, 2^48); (42%nat, 2^64)]
      NoRegions [FA; FK; S + 8; S + 28; S + 108; S + 56; (S + 8) / 2 ^ 3 + 2147450880; c1;
                 (S + 40) / 2 ^ 3 + 2147450880; S + 40; left] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x74c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSHCRET" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OSHCRET" T end; fail]|].
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|]. split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (29%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (31%bv : reg) ltac:(reflexivity)|]. split; [rg HR (7%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (30%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End HcRet.

(** +0x784: mode := EXLEN (slot 488 - 25), hold := 0, bits := 0, a2 := flags; FEXTRA picks EXLEN's entry *)
Section Mode.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S fl : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H19 : getr R 19 = zw ((S + 28) / 2 ^ 3 + 2147450880).
  Hypothesis H29 : getr R 28 = zw (S + 28).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hf : 0 <= fl < 2 ^ 32.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis Cf : cell s6a_segs M (S + 28) 4 fl.
  Hypothesis W8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 28) ltac:(lia)) as R24;
    rewrite shadow_of_div in R8, R24; unfold SHB in R8, R24;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2;
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D24 : 0 <= (S + 28) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  Lemma ios_mode_n : Z.land fl 1024 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ios_F) M s6a_rom)
                 (mkst R' (zw iex_N) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16184)) s6a_rom)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0 /\ getr R' 12 = zw fl
      /\ (forall q, reg_in q [11; 12; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hf0. pre. unfold ios_F, iex_N.
    symexF_open s6a_segs iosN_C 20%nat [true; true; true] [RVal (ELit 0); RVal (ELit 16209); RVal (ELit 0); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (30, EVar 33%nat); (1, EVar 34%nat); (19, EVar 35%nat); (28, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^48); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^32)]
      NoRegions [FA; (S + 8) / 2 ^ 3 + 2147450880; S + 8; (S + 28) / 2 ^ 3 + 2147450880; S + 28; fl] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x778))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc. all: try exact Hf0.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSMODEN" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OSMODEN" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|]. split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (12%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
    fr_done Hfr.
  Qed.

  Lemma ios_mode_p : Z.land fl 1024 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ios_F) M s6a_rom)
                 (mkst R' (zw iex_P) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16184)) s6a_rom)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0 /\ getr R' 12 = zw fl
      /\ (forall q, reg_in q [11; 12; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hf1. pre. unfold ios_F, iex_P.
    symexF_open s6a_segs iosP_C 20%nat [true; true; false] [RVal (ELit 0); RVal (ELit 16209); RVal (ELit 0); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (30, EVar 33%nat); (1, EVar 34%nat); (19, EVar 35%nat); (28, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^48); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^32)]
      NoRegions [FA; (S + 8) / 2 ^ 3 + 2147450880; S + 8; (S + 28) / 2 ^ 3 + 2147450880; S + 28; fl] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x778))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc. all: try exact Hf1.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSMODEP" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OSMODEP" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|]. split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (12%bv : reg) ltac:(first [reflexivity | f_equal; lia])|].
    fr_done Hfr.
  Qed.
End Mode.
End FXG.
