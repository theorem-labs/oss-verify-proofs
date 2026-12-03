(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of               's order loop body and IbA_Tab3p's pull:
   TABLE's order loop on the dsl ASan image. The head +0x618: bits >= 3 to the body +0x670; else one PULLBYTE (have <> 0:
   the byte at next, +0x640, its shadow byte checked; have = 0: in(in_desc, &next) at +0x630, its return +0x634). The body
   reads have from S + 156 (shadow byte through s6), stores have + 1, reads order[have] from infback.c's table (its
   shadow byte: the table's last granule is partial), stores lens[order[have]] = BITS(3) (shadow byte checked), reads
   ncode from S + 144 (shadow byte through s3), DROPBITS(3); back to the head (have + 1 < ncode) or on to the zero fill
   +0xa88. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_Tab1a IbA_Tab2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbIn6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** infback.c's order[19] in the ASan image (rodata, read from the image: None in the walk's memory) *)
Lemma ib_order_range : forall i, 0 <= i < 19 -> 0 <= arr_get order_a i < 19.
Proof.
  intros i Hi.
  assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10
              \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18) by lia.
  repeat (destruct E as [->|E]; [vm_compute; split; [intro HH; discriminate HH | reflexivity]|]).
  subst i. vm_compute; split; [intro HH; discriminate HH | reflexivity].
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit v1 (            , shared with         ): TEXT-LOCAL symexF access-goal fast path, word for word the
   replay-free         IbA_Cl1a.v hooks (its l.41-83). Profile of IbA_DistSym2a.ds_link (round p6): symexF_acc 60% of the
   sentence (250 calls, every rng fact tried with lia). The hooks try only the rng fact whose base occurs in the address. *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; symexF_acc_div
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.
Local Ltac symexF_acc_hook ::=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
          apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.
(*      (           's              block, copied word for word by             's A08 kit): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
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

Lemma iborder_chk : chk_rom s6a_segs IB_ORDER (tab_byte order_a) (2 * 19) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma iborder_u16 : tab_u16 order_a 19 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma iborder_cells : forall mem, roda_clear mem -> cells s6a_segs mem IB_ORDER 2 2 19 (arr_get order_a).
Proof.
  intros mem HM.
  apply (tab16_cells s6a_segs IB_ORDER order_a 19 mem iborder_chk iborder_u16); [| unfold IB_ORDER; lia | unfold IB_ORDER; lia].
  intros x Hx. apply HM. unfold IB_ORDER, RODA_LO, RODA_HI in *. lia.
Qed.

Lemma ib_order_read : forall mem (a : Z) i e,
  roda_clear mem -> 0 <= i < 19 -> a = IB_ORDER + 2 * i -> e = arr_get order_a i ->
  exists bs, rdn s6a_segs mem (zw a) 2 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a i e HM Hi -> ->. pose proof (iborder_cells mem HM i Hi) as Ci. unfold cell in Ci.
  pose proof (ib_order_range i Hi) as Hr.
  eexists. split; [exact Ci|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 2) with 16. lia.
Qed.

(* an order entry's two bytes share a granule (the table is 8-aligned, the entry 2-aligned) *)
Lemma iborder_gran : forall i, 0 <= i < 19 -> (IB_ORDER + 2 * i + 1) / 2 ^ 3 = (IB_ORDER + 2 * i) / 2 ^ 3
  /\ (IB_ORDER + 2 * i) mod 2 ^ 3 + 1 = (IB_ORDER + 2 * i + 1) mod 2 ^ 3.
Proof.
  intros i Hi. unfold IB_ORDER.
  assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10
              \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18) by lia.
  repeat (destruct E as [->|E]; [split; reflexivity|]). subst i. split; reflexivity.
Qed.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

(* the code points: the body, the PULLBYTE, in()'s return, the zero fill *)
Definition tab_OB : Z := (addr! (AddrA.f_inflateBack + 0x644)).
Definition tab_OR : Z := (addr! (AddrA.f_inflateBack + 0x608)).
Definition tab_X : Z := (addr! (AddrA.f_inflateBack + 0xa14)).
Definition itOB_C : cfg := CFG [] [] [] [tab_OB] [].
Definition itOX_C : cfg := CFG [] [] [] [tab_O; tab_X] [].
Definition itI_C : cfg := CFG [] [] [] [AddrA.f_ib_in] [].
Definition itN_C : cfg := CFG [] [] [] [IbIn6a.pcb_innull] [].

(** bits >= 3 at the head: straight to the body *)
Lemma tab_o_skip : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (bits : Z),
  getr R 18 = zw bits -> 3 <= bits < 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom) (mkst R' (zw tab_OB) M s6a_rom)
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R bits H18 Hb. unfold tab_O, tab_OB.
  symexF_open s6a_segs itOB_C 10%nat [true] (@nil (option expr)) [(18, EVar 32%nat)] [(32%nat, 64)]
    NoRegions [bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x5ec))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSKIP" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.

Lemma or8_small : forall bits, 0 <= bits <= 2 -> Z.lor bits 8 = bits + 8.
Proof.
  intros bits Hb. destruct (Z.eq_dec bits 0) as [->|]; [reflexivity|]. destruct (Z.eq_dec bits 1) as [->|]; [reflexivity|].
  replace bits with 2 by lia. reflexivity.
Qed.

(** bits <= 2, have <> 0: one PULLBYTE (as IbA_Tab1a's trip, but bits |= 8) *)
Section Pull.
  Variables (M : word -> option byte) (R : bvmap 5 word) (NF x hold bits b P L : Z).
  Hypothesis H23 : getr R 23 = zw (NF + 32).
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 2.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis AmN : LayoutA.amem_rng NF 64.
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cnx : cell s6a_segs M (NF + 32) 8 x.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Hypothesis WN : forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpN : rng RNG (NF + 32) 8.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    unfold SHB in H24;
    pose proof (shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx; unfold SHB in Rx;
    pose proof (Z.pow_le_mono_r 2 bits 2 ltac:(lia) ltac:(lia)) as P2.


  Lemma tab_o_byte : forall have, getr R 21 = zw have -> 0 < have < 2 ^ 31 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom)
                  (mkst R' (zw tab_OB) (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) s6a_rom)
      /\ getr R' 27 = zw (hold + b * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
      /\ (forall q, reg_in q [10; 11; 12; 18; 21; 27]%bv = false -> getr R' q = getr R q).
  Proof.
    intros have H21 Hhv. pre. pose proof (or8_small bits Hb) as OR8. unfold tab_O, tab_OB.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs itOB_C 30%nat [false; true; false] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (21, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^2); (34%nat, 3); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256)]
        NoRegions [NF + 32; hold; bits; have; x; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x5ec))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OBYTE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OB0" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G26-OB0" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [rewrite OR8; reflexivity | f_equal; lia
                                                               | match goal with |- ?G => idtac "G18-OB0" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs itOB_C 30%nat [false; true; true; true] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (21, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^2); (34%nat, 3); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8)]
        NoRegions [NF + 32; hold; bits; have; x; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x5ec))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OBYTE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OB1" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G26-OB1" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [rewrite OR8; reflexivity | f_equal; lia
                                                               | match goal with |- ?G => idtac "G18-OB1" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.

  (** from in()'s return with n bytes: s5 = n, the same byte *)
  Lemma tab_or_byte : forall n, getr R 10 = zw n -> 0 < n < 2 ^ 31 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_OR) M s6a_rom)
                  (mkst R' (zw tab_OB) (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) s6a_rom)
      /\ getr R' 27 = zw (hold + b * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 21 = zw (n - 1)
      /\ (forall q, reg_in q [10; 11; 12; 18; 21; 27]%bv = false -> getr R' q = getr R q).
  Proof.
    intros n H10 Hn. pre. pose proof (or8_small bits Hb) as OR8. unfold tab_OR, tab_OB.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs itOB_C 30%nat [true; false] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (10, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^2); (34%nat, 3); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256)]
        NoRegions [NF + 32; hold; bits; n; x; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x608))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ORBYTE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OR0" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G26-OR0" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [rewrite OR8; reflexivity | f_equal; lia
                                                               | match goal with |- ?G => idtac "G18-OR0" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs itOB_C 30%nat [true; true; true] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (10, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^2); (34%nat, 3); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8)]
        NoRegions [NF + 32; hold; bits; n; x; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x608))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ORBYTE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OR1" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G26-OR1" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [rewrite OR8; reflexivity | f_equal; lia
                                                               | match goal with |- ?G => idtac "G18-OR1" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.
End Pull.

(** bits <= 2, have = 0: in(in_desc from frame 392, &next) (jalr at +0x630; ra = +0x634) *)
Lemma tab_o_call : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP bits : Z),
  getr R 9 = zw FA -> getr R 23 = zw (NF + 32) -> getr R 18 = zw bits -> getr R 21 = zw 0 ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= CP < 2 ^ 63 -> 0 <= bits <= 2 ->
  cell s6a_segs M (FA + 432) 8 CP -> cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in ->
  rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw tab_O) M s6a_rom) (mkst R' (zw AddrA.f_ib_in) M s6a_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (NF + 32) /\ getr R' 1 = zw tab_OR
    /\ (forall q, reg_in q [1; 10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA NF CP bits H9 H23 H18 H21 HFA HNF HC Hb C392 C432 FpF. unfold tab_O, tab_OR.
  symexF_open s6a_segs itI_C 20%nat [false; false] [RVal (EVar 34%nat); RVal (ELit AddrA.f_ib_in)]
    [(9, EVar 32%nat); (23, EVar 33%nat); (18, EVar 35%nat); (21, ELit 0)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^63); (35%nat, 3)]
    NoRegions [FA; NF + 32; CP; bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x5ec))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OCALL" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OCALL" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** in() returned 0 inside the order loop: s5 = 0, to the refusal stub *)
Lemma tab_or_fail : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw tab_OR) M s6a_rom) (mkst R' (zw IbIn6a.pcb_innull) M s6a_rom)
    /\ getr R' 21 = zw 0 /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R H10. unfold tab_OR, IbIn6a.pcb_innull.
  symexF_open s6a_segs itN_C 10%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x608))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ORNULL" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
End FXG.
