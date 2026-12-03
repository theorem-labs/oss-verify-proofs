(*            (shared C5               , rules               ):                                 ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ZIB_A, arm group LEN (g-residue,           ): LEN's slow path on the dsl ASan image, the length code's first level
   (the ASan twin of                  ), in the footprint form:
   - ls_slow: from LEN's entry +0x14e8 with have < 6 or left < 258 to the slow entry ls_S (+0x1670);
   - ls_entry_hit / ls_entry_miss: from ls_S: s9 (= (S + 108) >> 3 at an arm's entry) parked in frame 176, &lencode
     (frame 424) and &lenbits (frame 408) loaded behind their shadow checks (s3 / s9 keep the shadow addresses),
     lencode, lenbits, the entry at BITS(lenbits) and its bits byte (shadow-checked); bits >= here.bits goes to here
     (ls_B, +0x17bc), else s4 = bits and the loop head (ls_H, +0x16e0).
   zlib 1.4 (unit-d           , read off                                 ; paths by                     ):
   - ls_slow: LEN's entry + 0x14d4 spills s4 = (S + 108) >> 3 to the frame temp FA + 240, then have < 6 (`bltu`) or
     left <= 257 (frame 392, `bgeu`) goes to the slow entry ls_S = + 0x1628;
   - ls_S: `sd a2,296(s1)` (put to its spill slot; a2 is a temporary from here on), &lencode (frame 424) and &lenbits
     (frame 408) behind their shadow checks (s3 / s10 keep the shadow addresses; the shadow base is s9), lencode,
     lenbits, the entry at BITS(lenbits), its bits byte (shadow-checked, into s8); bits >= here.bits goes to here
     (ls_B = + 0x1774), else `mv s6,s2` and the loop head (ls_H = + 0x1698). TT FF T / TFFF: the 1.3.1 vectors. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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
(* the first-level index BITS(lenbits) as the machine computes it (sllw -1, n; not; and hold), then the code table *)
Local Ltac idx := rewrite ?ls_idx0_probe, ?ls_idx0_probe' by lia; rewrite ?Z.mod_small by lia.
Local Ltac ls_side TAB :=
  idx;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (ctab_read_bits s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | idx; f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].

(* the code points: the slow entry, the have test (the loop head), here, in()'s return *)
(* zlib 1.4 (unit-d           ): ls_S + 0x1628 (1.3.1: + 0x1670), ls_B + 0x1774 (1.3.1: + 0x1c88); ls_H and ls_R
   happen to keep their 1.3.1 offsets *)
Definition ls_S : Z := (addr! (AddrA.f_inflateBack + 0x1628)).
Definition ls_H : Z := (addr! (AddrA.f_inflateBack + 0x1698)).
Definition ls_B : Z := (addr! (AddrA.f_inflateBack + 0x1774)).
Definition ls_R : Z := (addr! (AddrA.f_inflateBack + 0x16ac)).
Definition lsS_C : cfg := CFG [] [] [] [ls_S] [].
Definition lsH_C : cfg := CFG [] [] [] [ls_H] [].
Definition lsB_C : cfg := CFG [] [] [] [ls_B] [].

(** LEN's entry, have < 6 or left < 258: to the slow entry. zlib 1.4: the entry first spills s4 (= S4) to FA + 240 *)
Lemma ls_slow : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA have left S4 : Z),
  getr R 9 = zw FA -> getr R 21 = zw have -> getr R 20 = zw S4 ->
  0 < FA < 2 ^ 59 -> 0 <= have < 2 ^ 31 -> 0 <= left < 2 ^ 31 -> 0 <= S4 < 2 ^ 64 ->
  (have < 6 \/ left < 258) -> cell s6a_segs M (FA + 392) 8 left ->
  (forall x : word, FA + 240 <= bv_unsigned x < FA + 248 -> M x <> None) -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm LEN)) M s6a_rom)
                (mkst R' (zw ls_S) (wbytes M (zw (FA + 240)) (Z_to_le_bytes 8 S4)) s6a_rom)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA have left S4 H9 H21 H20 HFA Hhv Hl HS4 Hsl C392 WF Rf.
  unfold pcb_arm, ls_S; cbn [Z.eqb Pos.eqb TYPE STORED TABLE LEN]. symex_pc_lit.
  destruct (Z_lt_le_dec have 6) as [L6|G6].
  - symexF_open s6a_segs lsS_C 10%nat [true] (@nil (option expr))
      [(9, EVar 32%nat); (21, EVar 33%nat); (20, EVar 34%nat)]
      [(32%nat, 2^59); (33%nat, 6); (34%nat, 2^64)] NoRegions [FA; have; S4] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x14d4))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LSA" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LSA" T end; fail]
                      | fr_done Hfr].
  - symexF_open s6a_segs lsS_C 10%nat [false; true] [RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (21, EVar 33%nat); (20, EVar 34%nat)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^64); (35%nat, 258)] NoRegions [FA; have; S4; left] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x14d4))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LSB" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LSB" T end; fail]
                      | fr_done Hfr].
Qed.

Section Entry.
  (* zlib 1.4 (unit-d           ): PUT = a2 at the slow entry (stored to frame 296 first); the shadow base is s9;
     1.3.1 had s9 = (S + 108) >> 3 (parked in frame 344) and the shadow base in s8 *)
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S A n hold bits lb PUT : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H25 : getr R 25 = zw SHB.
  Hypothesis H12 : getr R 12 = zw PUT.
  Hypothesis HPUT : 0 <= PUT < 2 ^ 64.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hlb : 1 <= lb <= 15.
  Hypothesis Hix : BITSv hold lb < n.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis DAF : A + 4 * n <= FA \/ FA + 472 <= A.
  Hypothesis AmF : LayoutA.amem_rng FA 472.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis C424 : cell s6a_segs M (FA + 424) 8 (S + 120).
  Hypothesis C408 : cell s6a_segs M (FA + 408) 8 (S + 136).
  Hypothesis C104 : cell s6a_segs M (S + 120) 8 A.
  Hypothesis C120 : cell s6a_segs M (S + 136) 4 lb.
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis W296 : forall x : word, FA + 296 <= bv_unsigned x < FA + 304 -> M x <> None.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (BITSv_bound hold lb ltac:(lia)) as Bi;
    pose proof (code_bits_range (tab (BITSv hold lb))) as Rb;
    assert (B104 : 0 <= (S + 120) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B120 : 0 <= (S + 136) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    unfold SHB in H25;
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF; hide DAF;
    unfold ls_S; symex_pc_lit.

  (* zlib 1.4: the slow entry's store is put to its spill slot (1.3.1: s9 to the arm temp FA + 344) *)
  Definition ls_mem : word -> option byte := wbytes M (zw (FA + 296)) (Z_to_le_bytes 8 PUT).

  (** here.bits <= bits: to here, a0 = the entry *)
  Lemma ls_entry_hit : code_bits (tab (BITSv hold lb)) <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ls_S) M s6a_rom) (mkst R' (zw ls_B) ls_mem s6a_rom)
      /\ getr R' 10 = zw (A + 4 * BITSv hold lb) /\ getr R' 24 = zw (code_bits (tab (BITSv hold lb)))
      /\ getr R' 19 = zw ((S + 120) / 2 ^ 3 + 2147450880) /\ getr R' 26 = zw ((S + 136) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [10; 11; 12; 13; 19; 24; 26]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H18 H25 H12 HPUT HFA HS HA HAn Hh Hb Hlb Hix DSF DAF AmF AmS AmA ZS ZA C424 C408 C104 C120 TAB
              W296 Rf Rs Rsh RA RAsh.
    intros Hcb. pre. unfold ls_B, ls_mem.
    symexF_open s6a_segs lsB_C 30%nat [true; false; false; true]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
       RVal (ELit 0); RVal (EVar 40%nat)]
      [(9, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (12, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^64); (36%nat, 2^60); (37%nat, 2^60);
       (38%nat, 2^60); (39%nat, 16); (40%nat, 256)]
      NoRegions [FA; hold; bits; PUT; S + 120; S + 136; A; lb; code_bits (tab (BITSv hold lb))]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1628))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try idx.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (ls_side TAB).
    all: try (idx; symexF_acc).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LEH" G end.
    exists R'.
    split; [symex_pc_lit; lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms
                                                          | |- _ => idtac "HMS-LEH" T; fail end end|].
    split; [regv HR (10%bv : reg)|]. split; [regv HR (24%bv : reg)|].
    split; [regv HR (19%bv : reg)|]. split; [regv HR (26%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** bits < here.bits: s4 = bits, to the loop head *)
  Lemma ls_entry_miss : bits < code_bits (tab (BITSv hold lb)) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ls_S) M s6a_rom) (mkst R' (zw ls_H) ls_mem s6a_rom)
      /\ getr R' 10 = zw (A + 4 * BITSv hold lb) /\ getr R' 24 = zw (code_bits (tab (BITSv hold lb)))
      /\ getr R' 19 = zw ((S + 120) / 2 ^ 3 + 2147450880) /\ getr R' 26 = zw ((S + 136) / 2 ^ 3 + 2147450880)
      /\ getr R' 22 = zw bits
      /\ (forall q, reg_in q [10; 11; 12; 13; 19; 22; 24; 26]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H18 H25 H12 HPUT HFA HS HA HAn Hh Hb Hlb Hix DSF DAF AmF AmS AmA ZS ZA C424 C408 C104 C120 TAB
              W296 Rf Rs Rsh RA RAsh.
    intros Hcb. pre. unfold ls_H, ls_mem.
    symexF_open s6a_segs lsH_C 30%nat [true; false; false; false]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
       RVal (ELit 0); RVal (EVar 40%nat)]
      [(9, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (12, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^64); (36%nat, 2^60); (37%nat, 2^60);
       (38%nat, 2^60); (39%nat, 16); (40%nat, 256)]
      NoRegions [FA; hold; bits; PUT; S + 120; S + 136; A; lb; code_bits (tab (BITSv hold lb))]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1628))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try idx.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (ls_side TAB).
    all: try (idx; symexF_acc).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LEM" G end.
    exists R'.
    split; [symex_pc_lit; lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms
                                                          | |- _ => idtac "HMS-LEM" T; fail end end|].
    split; [regv HR (10%bv : reg)|]. split; [regv HR (24%bv : reg)|].
    split; [regv HR (19%bv : reg)|]. split; [regv HR (26%bv : reg)|]. split; [regv HR (22%bv : reg)|].
    fr_done Hfr.
  Qed.
End Entry.
End FXG.
