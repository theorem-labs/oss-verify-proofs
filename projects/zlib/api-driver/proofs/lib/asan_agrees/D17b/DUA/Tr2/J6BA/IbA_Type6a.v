(* ZIB_A, arm group Type (g-residue,           ): TYPE with last = 0, bits < 3, have = 0 on the dsl ASan image: the
   PULLBYTE after in() served (from +0x95c, type_pb_byte, the second half of IbA_Type2a.type_nb_byte) and the case where
   in() answers nothing (type_arm_C0, the twin of                            , through IbIn6a.ib_in_null_at).
   zlib 1.4 (unit-d           ): the PULLBYTE is + 0x960 .. + 0x998 and ends with `mv a2,s6` (put back in a2; s6 held
   it across in()); in() answering nothing goes to the stub + 0x2750 (IbIn6a.ib_in_null_at2). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbA_Type1a IbA_Type2a IbA_Type3a IbA_Type4a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

(** after in() served (have = n <> 0 in s5): one PULLBYTE from +0x95c, as in type_nb_byte past its have check *)
Lemma type_pb_byte : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word)
    (NF x hold bits have b P L PUT : Z),
  getr R 23 = zw (NF + 32) -> getr R 25 = zw SHB -> getr R 27 = zw hold -> getr R 18 = zw bits ->
  getr R 21 = zw have -> getr R 22 = zw PUT ->
  0 < NF < 2 ^ 47 -> 0 <= hold < 2 ^ 64 -> 0 <= bits <= 2 -> 0 < have < 2 ^ 31 -> 0 <= b < 256 ->
  0 <= PUT < 2 ^ 64 ->
  0 <= P -> 0 < L -> P + L <= 2 ^ 47 -> P <= x < P + L -> hold + b * 2 ^ bits < 2 ^ 64 ->
  LayoutA.amem_rng P L -> LayoutA.amem_rng NF 64 -> (P + L <= NF + 32 \/ NF + 40 <= P) ->
  shz s6a_segs M P L -> cell s6a_segs M (NF + 32) 8 x -> cell s6a_segs M x 1 b ->
  (forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None) ->
  rng RNG (NF + 32) 8 -> rng RNG P L -> rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1) ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ty_pb) M s6a_rom)
                (mkst R' (zw ty_sw) (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) s6a_rom)
    /\ getr R' 27 = zw (hold + b * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
    /\ getr R' 12 = zw PUT
    /\ (forall q, reg_in q [10; 11; 12; 18; 21; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R NF x hold bits have b P L PUT H23 H24 H26 H18 H21 H22 HNF Hh Hb Hhv Hbb HPUT HP HL HPL Hx Hov AmP AmN
    DPN Zp Cnx Cb WN Rn Rp Rsh.
  unfold SHB in H24. unfold ty_pb, ty_sw.
  pose proof (shadow_of_range x ltac:(lia)) as Rx. rewrite shadow_of_div in Rx. unfold SHB in Rx.
  destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
  assert (OR8 : Z.lor bits 8 = bits + 8).
  { destruct (Z.eq_dec bits 0) as [->|]; [reflexivity|]. destruct (Z.eq_dec bits 1) as [->|]; [reflexivity|].
    replace bits with 2 by lia. reflexivity. }
  destruct (Z.eq_dec k 0) as [-> | Hk0].
  - symexF_open s6a_segs ityS_C 30%nat [true] [RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat)]
      [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (21, EVar 35%nat);
       (22, EVar 36%nat)]
      [(32%nat, 2^48); (33%nat, 2^64); (34%nat, 3); (35%nat, 2^31); (36%nat, 2^64); (37%nat, 2^47); (38%nat, 256)]
      NoRegions [NF + 32; hold; bits; have; PUT; x; b] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x960))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try exact Rk.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PB0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-PB0" T end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by lia; lia
                                                             | match goal with |- ?G => idtac "G26" G end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [rewrite OR8; reflexivity | f_equal; lia
                                                             | match goal with |- ?G => idtac "G18" G end; fail]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
    symexF_open s6a_segs ityS_C 30%nat [false; false] [RVal (EVar 37%nat); RVal (EVar 39%nat); RVal (EVar 38%nat)]
      [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (21, EVar 35%nat);
       (22, EVar 36%nat)]
      [(32%nat, 2^48); (33%nat, 2^64); (34%nat, 3); (35%nat, 2^31); (36%nat, 2^64); (37%nat, 2^47); (38%nat, 256);
       (39%nat, 8)]
      NoRegions [NF + 32; hold; bits; have; PUT; x; b; k] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x960))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try exact Rk.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PB1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-PB1" T end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by lia; lia
                                                             | match goal with |- ?G => idtac "G26b" G end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [rewrite OR8; reflexivity | f_equal; lia
                                                             | match goal with |- ?G => idtac "G18b" G end; fail]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

Lemma ret_inret : ret_ok (zw ty_inret).
Proof. unfold ty_inret, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.

Section TypeC0.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).

  (** last = 0, bits < 3, have = 0, in() answers nothing: the head, the call, in_fail, inf_leave with Z_BUF_ERROR *)
  Lemma type_arm_C0 : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBARM v R -> IBVARS v (b_w b) R ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    is_mode (w_s (b_w b)) = TYPE -> is_last (w_s (b_w b)) = 0 ->
    0 <= ir_bits (w_r (b_w b)) < 3 -> ir_have (w_r (b_w b)) = 0 -> 0 <= ir_left (w_r (b_w b)) < 2 ^ 63 ->
    snd (ZArmsGen.ib_in (b_i b)) = [] -> zlength (snd (b_i b)) < 2 ^ 31 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TYPE)) M s6a_rom) (mkst R' (zw pcb_leave) M' s6a_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pcb_leave.
  Proof.
    intros b I0 R M HM HA HV CL Hm Hl Hb Hh0 Hlf Hn Hz.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    destruct HA as (HF & A20 & A26 & A19 & A24).
    pose proof HF as (F2 & F8 & F9 & F23 & F25 & F3 & F4 & F22). pose proof HV as (V27 & V18 & V21 & V12).
    rewrite Hh0 in V21.
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    assert (Sh12 : cell s6a_segs M (shadow_of (S + 12)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    pose proof (bm_last _ _ _ _ HM) as Cl. rewrite Hl in Cl.
    destruct (type_pre0 RNG M R FA S (ir_left (w_r (b_w b))) F9
                ltac:(lia) ltac:(lia) Hlf ltac:(tj_fs) Sh12 ltac:(tj_fs) Cl CL
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R1 & MS1 & R1_19 & FR1).
    (* zlib 1.4: in() through s10, in_desc from frame 432; put saved in s6 *)
    destruct (type_nb_call RNG M R1 FA (bc_NF v) (bc_CP v) (ir_bits (w_r (b_w b))) (bv_unsigned (getr R1 12))
                ltac:(rewrite FR1 by reflexivity; exact F9) ltac:(rewrite FR1 by reflexivity; exact F23)
                ltac:(rewrite FR1 by reflexivity; exact A26)
                ltac:(rewrite FR1 by reflexivity; exact V18) ltac:(rewrite FR1 by reflexivity; exact V21)
                (eq_sym (zw_u (getr R1 12)))
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (u64_range (getr R1 12)) ltac:(tj_fs)
                (fp_frame472 v RNG FP C))
      as (R2 & MS2 & R2_10 & R2_11 & R2_1 & R2_22 & FR2).
    destruct b as [w i o]. cbn [b_w b_i b_o] in *.
    destruct (ib_in_null_at2 v C RNG FP ty_inret (mkB w i o) w I0 R2 M ret_inret
                (fun M0 R0 H => type_inret_null RNG M0 R0 H) HM
                ltac:(unfold IBFIXL; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; repeat split; assumption)
                Hh0 CL
                R2_10 R2_11 R2_1 Hn Hz)
      as (R' & M' & MS3 & MF & HM' & HF' & HVL & CL' & R22 & R19).
    exists R', M'. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
    rewrite (back_step_type_null (mkB w i o) Hm (back_type_am_leave w Hl Hb Hh0) Hn).
    cbn [b_w b_i b_o]. rewrite (ib_in_fst_nil i Hn).
    unfold ib_arm_post.
    split; [exact MF|]. split; [reflexivity|].
    split; [exists 0, (ir_put (w_r (b_w (mkB (set_ret (null_in w) Z_BUF_ERROR) i o)))); rewrite bput_id; exact HM'|].
    split; [exact HF'|]. split; [exact HVL|]. split; [exact CL'|]. split; [exact R22 | exact R19].
  Qed.
End TypeC0.
End FXG.
