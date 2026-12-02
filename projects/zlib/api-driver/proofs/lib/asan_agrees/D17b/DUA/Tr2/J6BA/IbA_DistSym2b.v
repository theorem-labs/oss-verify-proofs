(* ZIB_A, arm group LEN (g-residue,           ): the distance code's second level on the dsl ASan image, its loop head
   and its hit, in the footprint form:
   - ds_have2: from dist_H2 with have != 0 to the pull dist_P2;
   - ds_call2: have = 0: in(in_desc (frame 432), &next) with here.val parked in s5 (a4 is not saved by in()),
     ra = ds_R2;
   - ds_ret2_ok / ds_ret2_null: from ds_R2: a4 = s5 (here.val back), s5 = in()'s answer; on to dist_P2 when it is not
     0, else to the in() failure stub;
   - ds_end2: from the hit dist_B2 (a0 = the second-level entry, a2 = its bits, the link's bits in a register):
     here.val (a4) / here.op (a3) behind their shadow checks, hold >>= link bits then here.bits, bits likewise,
     a1 = op & 64, to ds_E.
   zlib 1.4 (G, subagent of           ,           ; read off                                  l.125813-       and
   l.125863-      ): dist_H2 = + 0x1d20, dist_P2 = + 0x1d44, ds_R2 = + 0x1d38, dist_B2 = + 0x1de8, ds_E = + 0x1e38.
   The failure stub of this site is the SECOND one (+ 0x2750, IbIn6a.pcb_innull2). ds_end2: the link's bits are in
   s8; `mv s4,s6` gives s4 back the value the link saved (S4); then s6 = strm (frame 264), s3 = left (frame 392),
   s10 = in() (frame 400): the same exit registers as IbA_DistSym2a.ds_term. No in_desc load and no S + 144 reload. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbIn6a IbA_LenFast2a IbA_DistSym2a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac ls_side TAB :=
  rewrite ?Z.mod_small by lia;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition dist_P2 : Z := (addr! (AddrA.f_inflateBack + 0x1d44)).   (* the second level's pull *)
Definition ds_R2 : Z := (addr! (AddrA.f_inflateBack + 0x1d38)).     (* in()'s return there *)
Definition dsP2_C : cfg := CFG [] [] [] [dist_P2] [].
Definition dsI2_C : cfg := CFG [] [] [ELit AddrA.f_ib_in] [AddrA.f_ib_in] [].
Definition dsN2_C : cfg := CFG [] [] [] [pcb_innull2] [].

Lemma ds_R2_ret : ret_ok (zw ds_R2).
Proof. unfold ds_R2, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma ds_have2 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (have : Z),
  getr R 21 = zw have -> 0 < have < 2 ^ 31 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dist_H2) M s6a_rom) (mkst R' (zw dist_P2) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R have H21 Hhv. unfold dist_H2, dist_P2. symex_pc_lit.
  symexF_open s6a_segs dsP2_C 5%nat [true] (@nil (option expr)) [(21, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [have] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1d20))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DV2" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. first [exact (Hfr q) | apply Hfr; reflexivity].
Qed.

Lemma ds_call2 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP val : Z),
  getr R 9 = zw FA -> getr R 21 = zw 0 -> getr R 23 = zw (NF + 32) -> getr R 14 = zw val ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= CP < 2 ^ 63 -> 0 <= val < 2 ^ 16 ->
  cell s6a_segs M (FA + 432) 8 CP -> cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dist_H2) M s6a_rom) (mkst R' (zw AddrA.f_ib_in) M s6a_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (NF + 32) /\ getr R' 1 = zw ds_R2 /\ getr R' 21 = zw val
    /\ (forall q, reg_in q [1; 10; 11; 12; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA NF CP val H9 H21 H23 H14 HFA HNF HC Hv C392 C432 Rf. unfold dist_H2. symex_pc_lit.
  symexF_open s6a_segs dsI2_C 10%nat [false] [RVal (EVar 35%nat); RVal (ELit AddrA.f_ib_in)]
    [(9, EVar 32%nat); (21, ELit 0); (23, EVar 33%nat); (14, EVar 34%nat)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^16); (35%nat, 2^63)]
    NoRegions [FA; NF + 32; val; CP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1d20))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DC2" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; unfold ds_R2; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

Lemma ds_ret2_ok : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (n val : Z),
  getr R 10 = zw n -> getr R 21 = zw val -> 0 < n < 2 ^ 31 -> 0 <= val < 2 ^ 16 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ds_R2) M s6a_rom) (mkst R' (zw dist_P2) M s6a_rom)
    /\ getr R' 21 = zw n /\ getr R' 14 = zw val
    /\ (forall q, reg_in q [14; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R n val H10 H21 Hn Hv. unfold ds_R2, dist_P2. symex_pc_lit.
  symexF_open s6a_segs dsP2_C 5%nat [false] (@nil (option expr)) [(10, EVar 32%nat); (21, EVar 33%nat)]
    [(32%nat, 2^31); (33%nat, 2^16)] NoRegions [n; val] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1d38))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DO2" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

Lemma ds_ret2_null : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ds_R2) M s6a_rom) (mkst R' (zw pcb_innull2) M s6a_rom)
    /\ (forall q, reg_in q [14; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R H10. unfold ds_R2, pcb_innull2. symex_pc_lit.
  symexF_open s6a_segs dsN2_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1d38))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DN2" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.

Section AtB2.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S D n j lb1 hold bits ZP S4 left : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H10 : getr R 10 = zw (D + 4 * j).
  Hypothesis H12 : getr R 12 = zw (code_bits (tab j)).
  Hypothesis H19 : getr R 24 = zw lb1.
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H22 : getr R 22 = zw S4.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HD : 0 < D.
  Hypothesis HDn : D + 4 * n <= 2 ^ 47.
  Hypothesis Hj : 0 <= j < n.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hlb1 : 0 <= lb1.
  Hypothesis Hb : lb1 + code_bits (tab j) <= bits < 64.
  Hypothesis HZP : 0 <= ZP < 2 ^ 63.
  Hypothesis HS4 : 0 <= S4 < 2 ^ 64.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis AmD : LayoutA.amem_rng D (4 * n).
  Hypothesis ZD : shz0 s6a_segs M D (4 * n).
  Hypothesis TAB : cells s6a_segs M D 4 4 n tab.
  Hypothesis C264 : cell s6a_segs M (FA + 264) 8 ZP.
  Hypothesis C400 : cell s6a_segs M (FA + 392) 8 left.
  Hypothesis C400f : cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis RD : rng RNG D (4 * n).
  Hypothesis RDsh : rng RNG (D / 2 ^ 3 + 2147450880) ((D + 4 * n - 1) / 2 ^ 3 - D / 2 ^ 3 + 1).

  Lemma ds_end2 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw dist_B2) M s6a_rom) (mkst R' (zw ds_E) M s6a_rom)
      /\ getr R' 27 = zw (hold / 2 ^ lb1 / 2 ^ code_bits (tab j)) /\ getr R' 18 = zw (bits - lb1 - code_bits (tab j))
      /\ getr R' 14 = zw (code_val (tab j)) /\ getr R' 13 = zw (code_op (tab j))
      /\ getr R' 11 = zw (Z.land (code_op (tab j)) 64) /\ getr R' 22 = zw ZP /\ getr R' 19 = zw left
      /\ getr R' 26 = zw AddrA.f_ib_in /\ getr R' 20 = zw S4
      /\ (forall q, reg_in q [10; 11; 13; 14; 18; 26; 19; 20; 22; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H10 H12 H19 H26 H18 H24 H22 HFA HD HDn Hj Hh Hlb1 Hb HZP HS4 Hl AmD ZD TAB C264 C400 C400f Rf RD RDsh.
    pose proof (code_bits_range (tab j)). pose proof (code_val_range (tab j)). pose proof (code_op_range (tab j)).
    assert (Hh1 : 0 <= hold / 2 ^ lb1 < 2 ^ 64).
    { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]|].
      apply (Z.le_lt_trans _ hold); [apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia|] | lia].
      pose proof (Z.pow_pos_nonneg 2 lb1 ltac:(lia) ltac:(lia)). nia. }
    unfold SHB in H24. unfold dist_B2, ds_E. symex_pc_lit.
    symexF_open s6a_segs dsT_C 30%nat [false; false]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat);
       RVal (ELit AddrA.f_ib_in); RVal (EVar 42%nat)]
      [(9, EVar 32%nat); (10, EVar 33%nat); (12, EVar 34%nat); (24, EVar 35%nat); (27, EVar 36%nat);
       (18, EVar 37%nat); (25, ELit 2147450880); (22, EVar 43%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 64); (35%nat, 64); (36%nat, 2^64); (37%nat, 64); (38%nat, 65536);
       (39%nat, 2^63); (40%nat, 2^31); (41%nat, 2^60); (42%nat, 256); (43%nat, 2^64)]
      NoRegions [FA; D + 4 * j; code_bits (tab j); lb1; hold; bits; code_val (tab j); ZP; left; 0;
                 code_op (tab j); S4]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1de8))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (ls_side TAB).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DE2" G end.
    exists R'. split; [hms Hms|].
    split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; f_equal;
            rewrite (zalu_srl_small hold lb1) by lia; rewrite zalu_srl_small by lia; reflexivity|].
    split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (14%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (19%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as Q; rewrite Q; reflexivity|].
    fr_done Hfr.
  Qed.
End AtB2.
End FXG.
