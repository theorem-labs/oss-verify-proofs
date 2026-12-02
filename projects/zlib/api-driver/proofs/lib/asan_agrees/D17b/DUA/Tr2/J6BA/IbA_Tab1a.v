(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 inflateBack's TABLE arm, the header,
   on the dsl ASan image (                          ; offsets from AddrA.f_inflateBack). The arm +0x430 stores s9 to the
   arm temp FA + 344, then bits >= 14 goes to the counts (+0x548: s6 = left, s9 = in_desc, s11 = S + 156; the counts
   +0x554); else NEEDBITS(14)'s loop head +0x44c (a0 = bits, its copy s3 at the head). A trip takes the byte at next
   (+0x470; its shadow byte checked: the fast path when k = 0, the slow path's `blt` back to the load when k <> 0),
   next++ in `next`'s slot (s7), have--, hold += byte << bits, bits += 8; back to the head (old bits <= 5) or on to the
   counts. have = 0 calls in(in_desc, &next) (+0x454 .. jalr at +0x460; its return +0x464): 0 to the refusal stub
   (+0x2758), n to the byte.
   zlib 1.4 (unit-d           , read off                                 ): the arm + 0x410 spills s4 to FA + 240 and
   put (a2) to FA + 296; bits > 13 jumps to the counts + 0x518; else `mv a0,s2; li s8,6` and the loop head + 0x428
   (`mv s3,a0`); have = 0: in_desc from frame 432, in() is `jalr s10` (return + 0x43c), its refusal jumps to the stub
   + 0x2720; the byte + 0x448 (next's slot s7, the shadow byte off s9, the slow path + 0x484 back to the load at
   + 0x464); the loop test is `bltu s3,s8` (s8 = 6) at + 0x47c. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbIn6a.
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

(* the code points: NEEDBITS(14)'s head, in()'s return, the counts *)
Definition tab_H : Z := (addr! (AddrA.f_inflateBack + 0x428)).
Definition tab_R : Z := (addr! (AddrA.f_inflateBack + 0x43c)).
Definition tab_E : Z := (addr! (AddrA.f_inflateBack + 0x518)).
Definition itH_C : cfg := CFG [] [] [] [tab_H] [].
Definition itE_C : cfg := CFG [] [] [] [tab_E] [].
Definition itI_C : cfg := CFG [] [] [] [AddrA.f_ib_in] [].
Definition itN_C : cfg := CFG [] [] [] [IbIn6a.pcb_innull] [].

(** zlib 1.4: the arm's two spills (s4 to FA + 240, put = a2 to FA + 296) *)
Definition tab_spill (M : word -> option byte) (FA S4 P : Z) : word -> option byte :=
  wbytes (wbytes M (zw (FA + 240)) (Z_to_le_bytes 8 S4)) (zw (FA + 296)) (Z_to_le_bytes 8 P).

(** bits >= 14 at the arm (zlib 1.4): the two spills, a0 = 13, straight to the counts. P (put's a2) needs no bound:
    the spill stores its 64-bit value, whose bytes are P's (                       , SymEx2.Z_to_le_bytes_mod64) *)
Lemma tab_skip : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S4 P bits : Z),
  getr R 9 = zw FA -> getr R 20 = zw S4 -> getr R 12 = zw P -> getr R 18 = zw bits ->
  0 < FA < 2 ^ 59 -> FA mod 32 = 0 -> 0 <= S4 < 2 ^ 64 -> 14 <= bits < 64 ->
  (forall x : word, FA + 240 <= bv_unsigned x < FA + 248 -> M x <> None) ->
  (forall x : word, FA + 296 <= bv_unsigned x < FA + 304 -> M x <> None) ->
  rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TABLE)) M s6a_rom)
                (mkst R' (zw tab_E) (tab_spill M FA S4 P) s6a_rom)
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S4 P bits H9 H20 H12 H18 HFA HFAa HS4 Hb WF1 WF2 FpF.
  rewrite <- (zw_mod P) in H12. pose proof (Z.mod_pos_bound P (2 ^ 64) ltac:(lia)) as HP.
  unfold pcb_arm, tab_E, tab_spill. rewrite <- (Z_to_le_bytes_mod64 8 P) by lia.
  cbn [Z.eqb Pos.eqb TABLE STORED TYPE]. symex_pc_lit.
  symexF_open s6a_segs itE_C 10%nat [true] (@nil (option expr))
    [(9, EVar 32%nat); (20, EVar 33%nat); (12, EVar 34%nat); (18, EVar 35%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 64)]
    NoRegions [FA; S4; P mod 2 ^ 64; bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x410))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SKIP" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-SKIP" T end; fail]|].
  fr_done Hfr.
Qed.

(** bits <= 13 (zlib 1.4): the same spills, a0 = bits, s8 = 6 (the loop's bound), to the loop head *)
Lemma tab_head : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S4 P bits : Z),
  getr R 9 = zw FA -> getr R 20 = zw S4 -> getr R 12 = zw P -> getr R 18 = zw bits ->
  0 < FA < 2 ^ 59 -> FA mod 32 = 0 -> 0 <= S4 < 2 ^ 64 -> 0 <= bits <= 13 ->
  (forall x : word, FA + 240 <= bv_unsigned x < FA + 248 -> M x <> None) ->
  (forall x : word, FA + 296 <= bv_unsigned x < FA + 304 -> M x <> None) ->
  rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TABLE)) M s6a_rom)
                (mkst R' (zw tab_H) (tab_spill M FA S4 P) s6a_rom)
    /\ getr R' 10 = zw bits /\ getr R' 24 = zw 6
    /\ (forall q, reg_in q [10; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S4 P bits H9 H20 H12 H18 HFA HFAa HS4 Hb WF1 WF2 FpF.
  rewrite <- (zw_mod P) in H12. pose proof (Z.mod_pos_bound P (2 ^ 64) ltac:(lia)) as HP.
  unfold pcb_arm, tab_H, tab_spill. rewrite <- (Z_to_le_bytes_mod64 8 P) by lia.
  cbn [Z.eqb Pos.eqb TABLE STORED TYPE]. symex_pc_lit.
  symexF_open s6a_segs itH_C 10%nat [false] (@nil (option expr))
    [(9, EVar 32%nat); (20, EVar 33%nat); (12, EVar 34%nat); (18, EVar 35%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 14)]
    NoRegions [FA; S4; P mod 2 ^ 64; bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x410))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-HEAD" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-HEAD" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** the trip's byte: next x lies in a range [P, P + L) with shz shadow (an input buffer); next's slot NF + 32 and that
    range are LayoutA ranges. From the head (have <> 0, a0 = s2 = bits) *)
Section Trip.
  Variables (M : word -> option byte) (R : bvmap 5 word) (NF x hold bits b P L : Z).
  Hypothesis H23 : getr R 23 = zw (NF + 32).
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  (* zlib 1.4: the loop test is `bltu s3,s8` with s8 = 6 (tab_head) *)
  Hypothesis H8s : getr R 24 = zw 6.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 13.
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
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bits 13 ltac:(lia) ltac:(lia)) as P13.

  Lemma tab_step_h : forall have, getr R 10 = zw bits -> getr R 21 = zw have -> 0 < have < 2 ^ 31 -> bits <= 5 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_H) M s6a_rom)
                  (mkst R' (zw tab_H) (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) s6a_rom)
      /\ getr R' 27 = zw (hold + b * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 10 = zw (bits + 8)
      /\ getr R' 21 = zw (have - 1)
      /\ (forall q, reg_in q [10; 11; 12; 18; 19; 21; 27]%bv = false -> getr R' q = getr R q).
  Proof.
    intros have H10 H21 Hhv Hb5. pre. unfold tab_H.
    pose proof (Z.pow_le_mono_r 2 bits 5 ltac:(lia) ltac:(lia)) as P5.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs itH_C 30%nat [true; false; true] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (24, ELit 6); (27, EVar 33%nat); (18, EVar 34%nat); (10, EVar 34%nat);
         (21, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^5); (34%nat, 6); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256)]
        NoRegions [NF + 32; hold; bits; have; x; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x428))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPH0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-H0" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G26-H0" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs itH_C 30%nat [true; true; true; true] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (24, ELit 6); (27, EVar 33%nat); (18, EVar 34%nat); (10, EVar 34%nat);
         (21, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^5); (34%nat, 6); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8)]
        NoRegions [NF + 32; hold; bits; have; x; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x428))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPH1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-H1" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G26-H1" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.

  Lemma tab_step_e : forall have, getr R 10 = zw bits -> getr R 21 = zw have -> 0 < have < 2 ^ 31 -> 6 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_H) M s6a_rom)
                  (mkst R' (zw tab_E) (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) s6a_rom)
      /\ getr R' 27 = zw (hold + b * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
      /\ (forall q, reg_in q [10; 11; 12; 18; 19; 21; 27]%bv = false -> getr R' q = getr R q).
  Proof.
    intros have H10 H21 Hhv Hb6. pre. unfold tab_H, tab_E.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs itE_C 30%nat [true; false; false] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (24, ELit 6); (27, EVar 33%nat); (18, EVar 34%nat); (10, EVar 34%nat);
         (21, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256)]
        NoRegions [NF + 32; hold; bits; have; x; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x428))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-E0" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G26-E0" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs itE_C 30%nat [true; true; true; false] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (24, ELit 6); (27, EVar 33%nat); (18, EVar 34%nat); (10, EVar 34%nat);
         (21, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8)]
        NoRegions [NF + 32; hold; bits; have; x; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x428))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STEPE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-E1" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G26-E1" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.

  (** from in()'s return with n bytes: s5 = n, the same byte (the loop's copy of bits is s3, which in() keeps) *)
  Lemma tab_ret_h : forall n, getr R 19 = zw bits -> getr R 10 = zw n -> 0 < n < 2 ^ 31 -> bits <= 5 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_R) M s6a_rom)
                  (mkst R' (zw tab_H) (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) s6a_rom)
      /\ getr R' 27 = zw (hold + b * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 10 = zw (bits + 8)
      /\ getr R' 21 = zw (n - 1)
      /\ (forall q, reg_in q [10; 11; 12; 18; 21; 27]%bv = false -> getr R' q = getr R q).
  Proof.
    intros n H19 H10 Hn Hb5. pre. unfold tab_R, tab_H.
    pose proof (Z.pow_le_mono_r 2 bits 5 ltac:(lia) ltac:(lia)) as P5.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - (* zlib 1.4: in()'s n tested, then next, the shadow byte, the byte; the loop test against s8 *)
      symexF_open s6a_segs itH_C 30%nat [true; false; true] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (24, ELit 6); (27, EVar 33%nat); (18, EVar 34%nat); (19, EVar 34%nat);
         (10, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^5); (34%nat, 6); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256)]
        NoRegions [NF + 32; hold; bits; n; x; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x43c))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RETH0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RH0" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G26-RH0" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs itH_C 30%nat [true; true; true; true] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (24, ELit 6); (27, EVar 33%nat); (18, EVar 34%nat); (19, EVar 34%nat);
         (10, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^5); (34%nat, 6); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8)]
        NoRegions [NF + 32; hold; bits; n; x; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x43c))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RETH1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RH1" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G26-RH1" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.

  Lemma tab_ret_e : forall n, getr R 19 = zw bits -> getr R 10 = zw n -> 0 < n < 2 ^ 31 -> 6 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_R) M s6a_rom)
                  (mkst R' (zw tab_E) (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) s6a_rom)
      /\ getr R' 27 = zw (hold + b * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 21 = zw (n - 1)
      /\ (forall q, reg_in q [10; 11; 12; 18; 21; 27]%bv = false -> getr R' q = getr R q).
  Proof.
    intros n H19 H10 Hn Hb6. pre. unfold tab_R, tab_E.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs itE_C 30%nat [true; false; false] [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (24, ELit 6); (27, EVar 33%nat); (18, EVar 34%nat); (19, EVar 34%nat);
         (10, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256)]
        NoRegions [NF + 32; hold; bits; n; x; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x43c))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RETE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RE0" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G26-RE0" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs itE_C 30%nat [true; true; true; false] [RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 37%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (24, ELit 6); (27, EVar 33%nat); (18, EVar 34%nat); (19, EVar 34%nat);
         (10, EVar 35%nat)]
        [(32%nat, 2^48); (33%nat, 2^13); (34%nat, 14); (35%nat, 2^31); (36%nat, 2^47); (37%nat, 256); (38%nat, 8)]
        NoRegions [NF + 32; hold; bits; n; x; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x43c))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RETE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-RE1" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G26-RE1" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.
End Trip.

(** have = 0 at the head: in(in_desc from frame 432, &next) through s10 (zlib 1.4: ra = + 0x43c); s3 = bits *)
Lemma tab_call : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP bits : Z),
  getr R 9 = zw FA -> getr R 23 = zw (NF + 32) -> getr R 26 = zw AddrA.f_ib_in -> getr R 10 = zw bits ->
  getr R 21 = zw 0 ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= CP < 2 ^ 63 -> 0 <= bits <= 13 ->
  cell s6a_segs M (FA + 432) 8 CP ->
  rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw tab_H) M s6a_rom) (mkst R' (zw AddrA.f_ib_in) M s6a_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (NF + 32) /\ getr R' 1 = zw tab_R /\ getr R' 19 = zw bits
    /\ (forall q, reg_in q [1; 10; 11; 12; 19]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA NF CP bits H9 H23 H26 H10 H21 HFA HNF HC Hb C432 FpF. unfold tab_H, tab_R.
  symexF_open s6a_segs itI_C 20%nat [false] [RVal (EVar 34%nat)]
    [(9, EVar 32%nat); (23, EVar 33%nat); (26, ELit AddrA.f_ib_in); (10, EVar 35%nat); (21, ELit 0)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^63); (35%nat, 14)]
    NoRegions [FA; NF + 32; CP; bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x428))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CALL" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CALL" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** in() returned 0: s5 = 0, to the refusal stub *)
Lemma tab_ret_fail : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw tab_R) M s6a_rom) (mkst R' (zw IbIn6a.pcb_innull) M s6a_rom)
    /\ getr R' 21 = zw 0 /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R H10. unfold tab_R, IbIn6a.pcb_innull.
  symexF_open s6a_segs itN_C 10%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x43c))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RETNULL" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
End FXG.
