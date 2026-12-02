(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {'COMMENT-ADDR': 2}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             the both image's edition of                  (ASan text md5         , first 8): the entry, part 2, RE-WALKED on the both image from en_H (+0xac) to the TYPE test en_T (+0x2b4): L113215 .. L113345. BARE heads (the ASan text's spelling). What differs from the ASan code: NF is in s11 (x27), Z_STREAM_ERROR goes to s10 (x26), flush is in s3 (x19); UBSan adds four checks on this path (strm and the state are 8-aligned: `and ..,7; beqz`, L113241 / L113271 / L113328; the state read back is not null, L113325), so the walk takes ZP mod 8 = 0 and S mod 8 = 0 and has 21 branches (ASan 17); the both code fills MORE of the frame here: besides frame 560 := NF and frame 488 := BAD it stores frames 416, 464 (next_out), 536 (next_in), 304, 392, 312, 368 (flush), 360 (the state), 504, which the ASan code stores in parts 3 and 4; at the TYPE test a1 = mode, a3 = TYPE, a0 = BAD, a4 = ZP + 8, a5 = S + 8, a6 = S, a7 = next_in. hbuf's frame description is AddrAU.a_inflate_3 = (11-15 addr) (read by its content, L113222). The cells whose value is a shadow address are stated in the form x / 2 ^ 3 + 2147450880, the form the walk leaves (a `reflexivity` against shadow_of runs away: the ASan text's note). ia_en2 is RE-STATED; mrd_cell1A and hbuf_u8ro are the ASan text's. Other comments are the ASan text's and may name ASan numbers and registers. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_En2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): the entry, part 2 (+0xa8 .. +0x25c;             ), from the header
(* reloc_lits: moved to the unpatched link (         ) *)
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   point en_H (s1 = FA, s7 = NF, s2 = strm) to the TYPE test en_T, on the path every call of the model takes:
   - frame 528 := NF; hbuf's frame header (the stack magic, the frame description, inflate's pc) at NF; hbuf's shadow
     (f1 f1 f1 f1 04 f3 f3 f3) at shadow_of NF; s11 := Z_STREAM_ERROR;
   - inflateStateCheck and inflate's own checks pass, each load behind its shadow check: strm <> 0, zalloc <> 0,
     zfree <> 0, state <> 0, state->strm = strm, HEAD <= mode <= SYNC, next_out <> 0, next_in <> 0;
   - frame 496 := next_in, frame 488 := BAD (TYPEDO + 17); t2 = state + 8, s6 = its shadow, a2 = mode, a4 = TYPE.
   The early returns (Z_STREAM_ERROR to +0x4f20) are off this path: ictxA places strm, the state, the input and the
   output above 0, and the call's contract takes zalloc, zfree <> 0 and state->strm = strm as premises, as J6U's
   pro_run does. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Local Ltac sfo_sc_e := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_vb_e := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_e := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_sok_r := try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc_e := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
(*     speed: a fast path for the access goals, tried before E1/SymEx2F.symexF_acc: only the rng facts whose base occurs
   in the address, with symexF_acc's own eapply and side tactics; symexF_acc stays the fallback *)
Local Ltac acc_fast :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (?a, ?n) =>
      lazymatch a with
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (?X / 2 ^ 3 + _) =>
          match goal with
          | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
              match X with context [P] => idtac end;
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
                [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
          end
      | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?x =>
          match goal with
          | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ?lo ?len |- _ =>
              match x with context [lo] => idtac end;
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | lia | lia]
          end
      end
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

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P1, H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac divside :=
  lazymatch goal with
  | |- context [_ / 2 ^ 3] =>
      first [ Z.div_mod_to_equations; lia
            | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P |- _ => let A := fresh in assert (A : P) by exact H;
                                                 Z.div_mod_to_equations; lia end
            | match goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P1, H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P2 |- _ =>
                let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2;
                Z.div_mod_to_equations; lia end ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
(* a register's value: never `reflexivity` on a shadow_of goal (the conversion of Z.shiftr against the division
   runs away: 12 GB at 240 s); rewrite it to the division form first *)
Local Ltac rgv :=
  lazymatch goal with
  | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of] =>
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB; rewrite ?Z.shiftr_div_pow2 by lia; first [reflexivity | f_equal; lia]
  | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap] => f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; lia
  | |- _ => first [ reflexivity | f_equal; lia | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE; reflexivity ]
  end.
(*     speed ED.2 (             ,                  ;                +          +         ,       rounds q1-q4): slot's
   loop body is named slot_step (the same `first [..]` text; slot = the same tactic), so the long store-chain walks run as
   several sentences: frame 560 as `do 10 slot_step` + `slot`, the other frames as `slot2` (= slot's first 6 steps) +
   `slot_rest` (slot on a cell goal still open, idtac otherwise); agree_out's repeat as `do 10 ao_step` + `repeat ao_step`
   (the same step text). `do n t; repeat t` is `repeat t` when the first n steps succeed; slot_step never fails on an open
   cell goal of this walk, and steps after the goal closed do not run. *)
Local Ltac slot_step :=
  first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En1a.cell_write_same_eqA; [lia | first [reflexivity | f_equal; lia | rewrite ?Z.mod_mod by lia; lia]
                                              | lia | cbn; lia]
                | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; [| cbn; lia | cbn; lia | lia | cbn; lia
                                                                           | cbn; lia] ].
Local Ltac slot :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En1a.word_le_ZA;
  repeat slot_step.
Local Ltac slot2 := rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En1a.word_le_ZA; do 6 slot_step.
Local Ltac slot_rest := lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ _ _ _ _ => slot
  | |- _ => idtac end.
Local Ltac ao_step := apply agree_out_wbytes;
    [| lia
     | rewrite ?length_Z_to_le_bytes; cbn; lia
     | intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ].

(* one-byte cells and the bytes they read *)
Lemma mrd_cell1A : forall m a b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a 1 b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = Some (Z_to_bv 8 b).
Proof.
  intros m a b H. unfold cell in H. change (Z_to_le_bytes 1 b) with [Z_to_bv 8 b] in H.
  rewrite Mem.rdn_unfold in H. cbv beta iota in H. change (Mem.wa a) with (zw a).
  destruct (Mem.mrd s6a_segs m (zw a)) as [x|]; [|discriminate].
  rewrite Mem.rdn_unfold in H. cbv beta iota in H. injection H as Hb. rewrite Hb. reflexivity.
Qed.

(* hbuf's shadow from its eight byte stores *)
Lemma hbuf_u8ro : forall m A, 0 <= A -> A + 8 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m A 1 0xf1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (A + 1) 1 0xf1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (A + 2) 1 0xf1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (A + 3) 1 0xf1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (A + 4) 1 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (A + 5) 1 0xf3 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (A + 6) 1 0xf3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (A + 7) 1 0xf3 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_hbuf_sh.
Proof.
  intros m A HA HA8 C0 C1 C2 C3 C4 C5 C6 C7. unfold Arr.u8ro, Mem.bytes_at. split; [lia|]. split; [cbn; lia|].
  apply mrd_cell1A in C0, C1, C2, C3, C4, C5, C6, C7.
  intros i Hi. unfold ia_hbuf_sh in *. cbn [length map] in Hi.
  destruct i as [|i]; [cbn [Z.of_nat nth_error map]; rewrite Z.add_0_r; exact C0|].
  destruct i as [|i]; [exact C1|].
  destruct i as [|i]; [exact C2|].
  destruct i as [|i]; [exact C3|].
  destruct i as [|i]; [exact C4|].
  destruct i as [|i]; [exact C5|].
  destruct i as [|i]; [exact C6|].
  destruct i as [|i]; [exact C7|].
  lia.
Qed.

(* the TYPE test (bne mode, TYPE) *)
Definition en_T : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2b4)).   (* b2, both: L113345 `bne a1,a3` *)

Section En2.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA NF ZP S ZA ZF mode nout nin flush : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Local Abbreviation SH := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF).
  (* b2, both image: at en_H s1 = FA, s11 (x27) = NF, s2 = strm, s5 = SHB, s3 (x19) = flush *)
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw NF.
  Hypothesis H18 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush.
  Hypothesis Hfl : 0 <= flush <= 6.
  Hypothesis HFA : 2 ^ 20 <= FA < 2 ^ 47.
  Hypothesis HNF : 2 ^ 20 <= NF /\ NF + 64 <= 2 ^ 47.
  Hypothesis HZP : 0 < ZP /\ ZP + 112 <= 2 ^ 47.
  Hypothesis HS : 0 < S /\ S + 7176 <= 2 ^ 47.
  (* b2: UBSan's alignment checks of strm (L113241) and of the state (L113271, L113328) *)
  Hypothesis HZPa : ZP mod 8 = 0.
  Hypothesis HSa : S mod 8 = 0.
  Hypothesis HZA : 0 < ZA < 2 ^ 64.
  Hypothesis HZF : 0 < ZF < 2 ^ 64.
  Hypothesis Hmode : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= mode <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.SYNC.
  Hypothesis Hnout : 0 < nout < 2 ^ 64.
  Hypothesis Hnin : 0 < nin < 2 ^ 64.
  (* b2: the frame's slots reach FA + 568 (frame 560 is the highest; ASan 528) *)
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 568 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 568 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DNF : NF + 64 <= FA \/ FA + 568 <= NF.
  Hypothesis DNZ : NF + 64 <= ZP \/ ZP + 112 <= NF.
  Hypothesis DNS : NF + 64 <= S \/ S + 7176 <= NF.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 568.
  Hypothesis AmN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng NF 64.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis ZZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C64 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 64) 8 ZA.
  Hypothesis C72 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 72) 8 ZF.
  Hypothesis C56 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 56) 8 S.
  Hypothesis CS0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 8 ZP.
  Hypothesis CS8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 8) 4 mode.
  Hypothesis C24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 24) 8 nout.
  Hypothesis C0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 8 nin.
  Hypothesis WF : forall x : word, FA <= bv_unsigned x < FA + 568 -> M x <> None.
  Hypothesis WN : forall x : word, NF <= bv_unsigned x < NF + 64 -> M x <> None.
  Hypothesis WNs : forall x : word, SH <= bv_unsigned x < SH + 8 -> M x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 568.
  Hypothesis Rn : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG NF 64.
  Hypothesis Rns : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (NF / 2 ^ 3 + 2147450880) 8.
  Hypothesis Rz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rzsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  (* zlib 1.4 (                 ): the same path and reads; the registers at the TYPE test are a1 = mode, a2 = BAD,
     a3 = TYPE, a4 = state, t2 = next_in; frame 496 := next_in moved to part 4 (InflA_En4a); hbuf's frame description
     stays at       in the issued image (my relinked listing shows (11-15 addr); its data addresses differ) *)
  (* b2, both image: the registers at the TYPE test: s8 = shadow NF, s10 = -2, a7 = next_in, a4 = ZP + 8, a6 = S,
     a5 = S + 8, a1 = mode, a0 = BAD, a3 = TYPE; the frame cells this part fills; hbuf's frame and its shadow *)
  (**     Qed cut of ia_en2 (             , round j9; one Qed was 2.09 s u): the statement is the proof state after the walk's
      `exists R1. eexists. split; [exact Hms|]` (printed by a       build, round j8;          's                  ,          's
      copy, +                   ), its proof the original tactics from there to the end. Hms's two PCs are stated the
      way symex_pc_lit builds them (@BV 64 z, proof by vm_compute), so `exact` matches the walk's Hms *)
  Lemma ia_en2_post :
    forall (HZ7 : Z.land ZP 7 = 0),
    forall (HS7 : Z.land S 7 = 0),
    forall (RN : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW) <= SH < 2 ^ 60),
    forall (ANZ : lhd ((NF + 56) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW) + 1 <= ZP \/ ZP + 112 <= (NF + 56) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))),
    forall (ANS : lhd ((NF + 56) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW) + 1 <= S \/ S + 7176 <= (NF + 56) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))),
    forall (ANF : lhd (SH + 1 <= FA \/ FA + 568 <= SH)),
    forall (ANN : lhd (SH + 1 <= NF \/ NF + 64 <= SH)),
    forall (ESH : SH = NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)),
    forall (R1 : bvmap 5 word),
    forall (HR : regs_ok (mkE R ([FA; NF; ZP; ZA; ZF; S; mode; nout; nin; flush] ++ NoVals) F0 F0') [EVar 0; EVar 1; EVar 2; EVar 3; EVar 4; EVar 5; EVar 6; EVar 7; EVar 8; EVar 32; ELit 16209; ESx 32 (EVar 38); ELit 16384; ELit 16191; EAdd (EVar 34) (ELit 8); EAdd (EVar 37) (ELit 8); EVar 37; EVar 40; EVar 34; EVar 41; EVar 20; ELit (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); EVar 22; EVar 23; EAdd (EShr (EVar 33) 3) (ELit (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)); EVar 25; ELit (-2); EVar 33; EVar 28; EVar 29; EVar 30; EVar 31] R1),
    forall (Hfr : forall r : reg, reg_in r [10%bv; 11%bv; 12%bv; 13%bv; 14%bv; 15%bv; 16%bv; 17%bv; 24%bv; 26%bv] = false -> getr R1 r = getr R r),
    forall (Hinv : inv_ok s6a_segs M (mkE R ([FA; NF; ZP; ZA; ZF; S; mode; nout; nin; flush] ++ NoVals) F0 F0') {| s_pc := ELit (addr! (AddrAU.f_inflate + 0x2b4)); s_regs := [EVar 0; EVar 1; EVar 2; EVar 3; EVar 4; EVar 5; EVar 6; EVar 7; EVar 8; EVar 32; ELit 16209; ESx 32 (EVar 38); ELit 16384; ELit 16191; EAdd (EVar 34) (ELit 8); EAdd (EVar 37) (ELit 8); EVar 37; EVar 40; EVar 34; EVar 41; EVar 20; ELit (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); EVar 22; EVar 23; EAdd (EShr (EVar 33) 3) (ELit (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)); EVar 25; ELit (-2); EVar 33; EVar 28; EVar 29; EVar 30; EVar 31]; s_log := [{| e_s := EVar 32; e_k := 488; e_w := 8; e_v := ELit 16209 |}; {| e_s := EVar 32; e_k := 504; e_w := 8; e_v := EAdd (EShr (EAdd (EVar 37) (ELit 8)) 3) (ELit (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)) |}; {| e_s := EVar 32; e_k := 360; e_w := 8; e_v := EVar 37 |}; {| e_s := EVar 32; e_k := 368; e_w := 8; e_v := EVar 41 |}; {| e_s := EVar 32; e_k := 312; e_w := 8; e_v := EAdd (EVar 34) (ELit 24) |}; {| e_s := EVar 32; e_k := 392; e_w := 8; e_v := EAdd (EVar 34) (ELit 8) |}; {| e_s := EVar 32; e_k := 304; e_w := 8; e_v := EAdd (EShr (EVar 34) 3) (ELit (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)) |}; {| e_s := EVar 32; e_k := 536; e_w := 8; e_v := EVar 40 |}; {| e_s := EVar 32; e_k := 464; e_w := 8; e_v := EVar 39 |}; {| e_s := EVar 32; e_k := 416; e_w := 8; e_v := EAdd (EShr (EAdd (EVar 34) (ELit 24)) 3) (ELit (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)) |}; {| e_s := EShr (EVar 33) 3; e_k := 2147450883; e_w := 1; e_v := ELit (-15) |}; {| e_s := EShr (EVar 33) 3; e_k := 2147450882; e_w := 1; e_v := ELit (-15) |}; {| e_s := EShr (EVar 33) 3; e_k := 2147450881; e_w := 1; e_v := ELit (-15) |}; {| e_s := EShr (EVar 33) 3; e_k := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); e_w := 1; e_v := ELit (-15) |}; {| e_s := EShr (EVar 33) 3; e_k := 2147450887; e_w := 1; e_v := ELit (-13) |}; {| e_s := EShr (EVar 33) 3; e_k := 2147450886; e_w := 1; e_v := ELit (-13) |}; {| e_s := EShr (EVar 33) 3; e_k := 2147450885; e_w := 1; e_v := ELit (-13) |}; {| e_s := EShr (EVar 33) 3; e_k := 2147450884; e_w := 1; e_v := ELit 4 |}; {| e_s := EVar 33; e_k := 16; e_w := 8; e_v := ELit AddrAU.f_inflate |}; {| e_s := EVar 33; e_k := 8; e_w := 8; e_v := ELit AddrAU.a_inflate_3 |}; {| e_s := EVar 33; e_k := 0; e_w := 8; e_v := ELit 1102416563 |}; {| e_s := EVar 32; e_k := 560; e_w := 8; e_v := EVar 33 |}]; s_next := 42; s_vb := [(32%nat, 140737488355328); (33%nat, 140737488355328); (34%nat, 140737488355328); (35%nat, 18446744073709551616); (36%nat, 18446744073709551616); (37%nat, 140737488355328); (38%nat, 4294967296); (39%nat, 18446744073709551616); (40%nat, 18446744073709551616); (41%nat, 7); (0%nat, 18446744073709551616); (1%nat, 18446744073709551616); (2%nat, 18446744073709551616); (3%nat, 18446744073709551616); (4%nat, 18446744073709551616); (5%nat, 18446744073709551616); (6%nat, 18446744073709551616); (7%nat, 18446744073709551616); (8%nat, 18446744073709551616); (9%nat, 18446744073709551616); (10%nat, 18446744073709551616); (11%nat, 18446744073709551616); (12%nat, 18446744073709551616); (13%nat, 18446744073709551616); (14%nat, 18446744073709551616); (15%nat, 18446744073709551616); (16%nat, 18446744073709551616); (17%nat, 18446744073709551616); (18%nat, 18446744073709551616); (19%nat, 18446744073709551616); (20%nat, 18446744073709551616); (21%nat, 18446744073709551616); (22%nat, 18446744073709551616); (23%nat, 18446744073709551616); (24%nat, 18446744073709551616); (25%nat, 18446744073709551616); (26%nat, 18446744073709551616); (27%nat, 18446744073709551616); (28%nat, 18446744073709551616); (29%nat, 18446744073709551616); (30%nat, 18446744073709551616); (31%nat, 18446744073709551616)]; s_flat := [{| r_s := EVar 32; r_lo := 304; r_hi := 568 |}; {| r_s := EVar 33; r_lo := 0; r_hi := 24 |}; {| r_s := EShr (EVar 33) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450888 |}; {| r_s := EShr (EAdd (EVar 34) (ELit 64)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}; {| r_s := EVar 34; r_lo := 0; r_hi := 80 |}; {| r_s := EShr (EAdd (EVar 34) (ELit 72)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}; {| r_s := EShr (EAdd (EVar 34) (ELit 56)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}; {| r_s := EShr (EVar 37) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}; {| r_s := EVar 37; r_lo := 0; r_hi := 12 |}; {| r_s := EShr (EAdd (EVar 37) (ELit 8)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}; {| r_s := EShr (EAdd (EVar 34) (ELit 24)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}; {| r_s := EShr (EVar 34) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}; {| r_s := EVar 32; r_lo := 560; r_hi := 568 |}; {| r_s := EVar 33; r_lo := 0; r_hi := 8 |}; {| r_s := EVar 33; r_lo := 8; r_hi := 16 |}; {| r_s := EVar 33; r_lo := 16; r_hi := 24 |}; {| r_s := EShr (EVar 33) 3; r_lo := 2147450884; r_hi := 2147450885 |}; {| r_s := EShr (EVar 33) 3; r_lo := 2147450885; r_hi := 2147450886 |}; {| r_s := EShr (EVar 33) 3; r_lo := 2147450886; r_hi := 2147450887 |}; {| r_s := EShr (EVar 33) 3; r_lo := 2147450887; r_hi := 2147450888 |}; {| r_s := EShr (EVar 33) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}; {| r_s := EShr (EVar 33) 3; r_lo := 2147450881; r_hi := 2147450882 |}; {| r_s := EShr (EVar 33) 3; r_lo := 2147450882; r_hi := 2147450883 |}; {| r_s := EShr (EVar 33) 3; r_lo := 2147450883; r_hi := 2147450884 |}; {| r_s := EVar 32; r_lo := 416; r_hi := 424 |}; {| r_s := EVar 32; r_lo := 464; r_hi := 472 |}; {| r_s := EVar 32; r_lo := 536; r_hi := 544 |}; {| r_s := EVar 32; r_lo := 304; r_hi := 312 |}; {| r_s := EVar 32; r_lo := 392; r_hi := 400 |}; {| r_s := EVar 32; r_lo := 312; r_hi := 320 |}; {| r_s := EVar 32; r_lo := 368; r_hi := 376 |}; {| r_s := EVar 32; r_lo := 360; r_hi := 368 |}; {| r_s := EVar 32; r_lo := 504; r_hi := 512 |}; {| r_s := EVar 32; r_lo := 488; r_hi := 496 |}]; s_dj := [({| r_s := EShr (EVar 34) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EVar 33; r_lo := 0; r_hi := 24 |}); ({| r_s := EShr (EVar 34) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EShr (EVar 33) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450888 |}); ({| r_s := EShr (EVar 34) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EVar 32; r_lo := 304; r_hi := 568 |}); ({| r_s := EShr (EAdd (EVar 34) (ELit 24)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EVar 33; r_lo := 0; r_hi := 24 |}); ({| r_s := EShr (EAdd (EVar 34) (ELit 24)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EShr (EVar 33) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450888 |}); ({| r_s := EShr (EAdd (EVar 34) (ELit 24)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EVar 32; r_lo := 304; r_hi := 568 |}); ({| r_s := EShr (EAdd (EVar 37) (ELit 8)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EVar 32; r_lo := 304; r_hi := 568 |}); ({| r_s := EShr (EAdd (EVar 37) (ELit 8)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EVar 33; r_lo := 0; r_hi := 24 |}); ({| r_s := EShr (EAdd (EVar 37) (ELit 8)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EShr (EVar 33) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450888 |}); ({| r_s := EVar 37; r_lo := 0; r_hi := 12 |}, {| r_s := EVar 32; r_lo := 304; r_hi := 568 |}); ({| r_s := EVar 37; r_lo := 0; r_hi := 12 |}, {| r_s := EVar 33; r_lo := 0; r_hi := 24 |}); ({| r_s := EVar 37; r_lo := 0; r_hi := 12 |}, {| r_s := EShr (EVar 33) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450888 |}); ({| r_s := EShr (EVar 37) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EVar 32; r_lo := 304; r_hi := 568 |}); ({| r_s := EShr (EVar 37) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EVar 33; r_lo := 0; r_hi := 24 |}); ({| r_s := EShr (EVar 37) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EShr (EVar 33) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450888 |}); ({| r_s := EShr (EAdd (EVar 34) (ELit 56)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EVar 32; r_lo := 304; r_hi := 568 |}); ({| r_s := EShr (EAdd (EVar 34) (ELit 56)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EVar 33; r_lo := 0; r_hi := 24 |}); ({| r_s := EShr (EAdd (EVar 34) (ELit 56)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EShr (EVar 33) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450888 |}); ({| r_s := EShr (EAdd (EVar 34) (ELit 72)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EVar 32; r_lo := 304; r_hi := 568 |}); ({| r_s := EShr (EAdd (EVar 34) (ELit 72)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EVar 33; r_lo := 0; r_hi := 24 |}); ({| r_s := EShr (EAdd (EVar 34) (ELit 72)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EShr (EVar 33) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450888 |}); ({| r_s := EVar 34; r_lo := 0; r_hi := 80 |}, {| r_s := EVar 32; r_lo := 304; r_hi := 568 |}); ({| r_s := EVar 34; r_lo := 0; r_hi := 80 |}, {| r_s := EVar 33; r_lo := 0; r_hi := 24 |}); ({| r_s := EVar 34; r_lo := 0; r_hi := 80 |}, {| r_s := EShr (EVar 33) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450888 |}); ({| r_s := EShr (EAdd (EVar 34) (ELit 64)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EVar 32; r_lo := 304; r_hi := 568 |}); ({| r_s := EShr (EAdd (EVar 34) (ELit 64)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EVar 33; r_lo := 0; r_hi := 24 |}); ({| r_s := EShr (EAdd (EVar 34) (ELit 64)) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}, {| r_s := EShr (EVar 33) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450888 |})]; s_sok := [{| r_s := EVar 32; r_lo := 560; r_hi := 568 |}; {| r_s := EVar 33; r_lo := 0; r_hi := 8 |}; {| r_s := EVar 33; r_lo := 8; r_hi := 16 |}; {| r_s := EVar 33; r_lo := 16; r_hi := 24 |}; {| r_s := EShr (EVar 33) 3; r_lo := 2147450884; r_hi := 2147450885 |}; {| r_s := EShr (EVar 33) 3; r_lo := 2147450885; r_hi := 2147450886 |}; {| r_s := EShr (EVar 33) 3; r_lo := 2147450886; r_hi := 2147450887 |}; {| r_s := EShr (EVar 33) 3; r_lo := 2147450887; r_hi := 2147450888 |}; {| r_s := EShr (EVar 33) 3; r_lo := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW); r_hi := 2147450881 |}; {| r_s := EShr (EVar 33) 3; r_lo := 2147450881; r_hi := 2147450882 |}; {| r_s := EShr (EVar 33) 3; r_lo := 2147450882; r_hi := 2147450883 |}; {| r_s := EShr (EVar 33) 3; r_lo := 2147450883; r_hi := 2147450884 |}; {| r_s := EVar 32; r_lo := 416; r_hi := 424 |}; {| r_s := EVar 32; r_lo := 464; r_hi := 472 |}; {| r_s := EVar 32; r_lo := 536; r_hi := 544 |}; {| r_s := EVar 32; r_lo := 304; r_hi := 312 |}; {| r_s := EVar 32; r_lo := 392; r_hi := 400 |}; {| r_s := EVar 32; r_lo := 312; r_hi := 320 |}; {| r_s := EVar 32; r_lo := 368; r_hi := 376 |}; {| r_s := EVar 32; r_lo := 360; r_hi := 368 |}; {| r_s := EVar 32; r_lo := 504; r_hi := 512 |}; {| r_s := EVar 32; r_lo := 488; r_hi := 496 |}]; s_rd := [(EVar 34, 0, 8%nat, EVar 40); (EShr (EVar 34) 3, (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW), 1%nat, ELit 0); (EVar 34, 24, 8%nat, EVar 39); (EShr (EAdd (EVar 34) (ELit 24)) 3, (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW), 1%nat, ELit 0); (EVar 37, 8, 4%nat, EVar 38); (EShr (EAdd (EVar 37) (ELit 8)) 3, (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW), 1%nat, ELit 0); (EVar 37, 0, 8%nat, EVar 34); (EShr (EVar 37) 3, (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW), 1%nat, ELit 0); (EVar 34, 56, 8%nat, EVar 37); (EShr (EAdd (EVar 34) (ELit 56)) 3, (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW), 1%nat, ELit 0); (EVar 34, 72, 8%nat, EVar 36); (EShr (EAdd (EVar 34) (ELit 72)) 3, (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW), 1%nat, ELit 0); (EVar 34, 64, 8%nat, EVar 35); (EShr (EAdd (EVar 34) (ELit 64)) 3, (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW), 1%nat, ELit 0)] |}),
    forall (Hms : mstepsF s6a_segs RNG (mkst R (@BV 64 (addr! (AddrAU.f_inflate + 0xac)) ltac:(vm_compute; exact I)) M s6a_rom) (mkst R1 (@BV 64 (addr! (AddrAU.f_inflate + 0x2b4)) ltac:(vm_compute; exact I)) (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) s6a_rom)),
    getr R1 24 = zw SH /\ getr R1 26 = zw (-2) /\ getr R1 17 = zw nin /\ getr R1 14 = zw (ZP + 8) /\ getr R1 16 = zw S /\ getr R1 15 = zw (S + 8) /\ getr R1 11 = zw mode /\ getr R1 10 = zw BAD /\ getr R1 13 = zw TYPE /\ (forall q : reg, reg_in q [10%bv; 11%bv; 12%bv; 13%bv; 14%bv; 15%bv; 16%bv; 17%bv; 24%bv; 26%bv] = false -> getr R1 q = getr R q) /\ agree_out [(FA + 304, 16); (FA + 360, 16); (FA + 392, 8); (FA + 416, 8); (FA + 464, 8); (FA + 488, 8); (FA + 504, 8); (FA + 536, 8); (FA + 560, 8); (NF, 24); (SH, 8)] M (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) /\ (forall x : word, M x <> None -> wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209) x <> None) /\ cell s6a_segs (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) (FA + 560) 8 NF /\ cell s6a_segs (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) (FA + 488) 8 BAD /\ cell s6a_segs (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) (FA + 416) 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)) /\ cell s6a_segs (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) (FA + 464) 8 nout /\ cell s6a_segs (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) (FA + 536) 8 nin /\ cell s6a_segs (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) (FA + 304) 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)) /\ cell s6a_segs (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) (FA + 392) 8 (ZP + 8) /\ cell s6a_segs (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) (FA + 312) 8 (ZP + 24) /\ cell s6a_segs (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) (FA + 368) 8 flush /\ cell s6a_segs (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) (FA + 360) 8 S /\ cell s6a_segs (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) (FA + 504) 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)) /\ cell s6a_segs (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) NF 8 1102416563 /\ cell s6a_segs (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) (NF + 8) 8 AddrAU.a_inflate_3 /\ cell s6a_segs (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) (NF + 16) 8 AddrAU.f_inflate /\ Arr.u8ro s6a_segs (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 560)) (Z_to_le_bytes 8 NF)) (zw NF) (Z_to_le_bytes 8 1102416563)) (zw (NF + 8)) (Z_to_le_bytes 8 AddrAU.a_inflate_3)) (zw (NF + 16)) (Z_to_le_bytes 8 AddrAU.f_inflate)) (zw (NF / 2 ^ 3 + 2147450884)) (Z_to_le_bytes 1 4)) (zw (NF / 2 ^ 3 + 2147450885)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450886)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + 2147450887)) (Z_to_le_bytes 1 (-13))) (zw (NF / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW))) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450881)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450882)) (Z_to_le_bytes 1 (-15))) (zw (NF / 2 ^ 3 + 2147450883)) (Z_to_le_bytes 1 (-15))) (zw (FA + 416)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 464)) (Z_to_le_bytes 8 nout)) (zw (FA + 536)) (Z_to_le_bytes 8 nin)) (zw (FA + 304)) (Z_to_le_bytes 8 (ZP / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 392)) (Z_to_le_bytes 8 (ZP + 8))) (zw (FA + 312)) (Z_to_le_bytes 8 (ZP + 24))) (zw (FA + 368)) (Z_to_le_bytes 8 flush)) (zw (FA + 360)) (Z_to_le_bytes 8 S)) (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 8) / 2 ^ 3 + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KLOW)))) (zw (FA + 488)) (Z_to_le_bytes 8 16209)) SH ia_hbuf_sh.
  Proof.
    (* the two Section hypotheses ia_en2's proof changes before this point (its `unfold SHB in RN, H25` and
       `unfold HEAD, SYNC in Hmode`): the cut sees the Section's own forms *)
    unfold SHB in H25. unfold HEAD, SYNC in Hmode.
    intros HZ7 HS7 RN ANZ ANS ANF ANN ESH R1 HR Hfr Hinv Hms.
    clear DZF DSF DZS DNZ DNS ANZ ANS. unfold lhd in DNF, ANF, ANN.
    unfold shadow_of, SHB in ANF, ANN. rewrite Z.shiftr_div_pow2 in ANF, ANN by lia.
    pose proof (LayoutA.shadow_apart_or NF 64 FA 568 (NF + 56) AmN AmF ltac:(lia)) as ANF7.
    pose proof (LayoutA.shadow_apart_or NF 64 NF 64 (NF + 56) AmN AmN ltac:(lia)) as ANN7.
    unfold shadow_of, SHB in ANF7, ANN7. rewrite Z.shiftr_div_pow2 in ANF7, ANN7 by lia.
    assert (Q8 : (NF + 56) / 2 ^ 3 = NF / 2 ^ 3 + 7) by (clear - HNF; Z.div_mod_to_equations; lia).
    (*     (round p2): `clear - HNF` first; the lia read the whole walk context (1.94 s in round p1) *)
    rewrite Q8 in ANF7, ANN7. clear Q8.
    split; [symex_reg HR (24%bv : reg) as A; rewrite A, ESH; rgv|].
    split; [symex_reg HR (26%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (17%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (16%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (15%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; rgv|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; rgv|].
    split; [fr_done Hfr|].
    rewrite ESH. clear HR Hfr Hinv Hms.
    clear C64 C72 C56 CS0 CS8 C24 C0 ZZ ZS WF WN WNs Rf Rn Rns Rz Rs Rzsh Rsh AmF AmN AmZ AmS HZA HZF Hnout Hnin.
    split.
    { rewrite ?word_le_ZA.
      do 10 ao_step.
      repeat ao_step.
      apply agree_out_refl. }
    split; [intros x Hx; repeat apply wbytes_grows; exact Hx|].
    split.                        (* frame 560 = NF *)
    1: (rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En1a.word_le_ZA; do 10 slot_step).
    1: slot.
    split; [unfold BAD; slot|].   (* frame 488 = BAD *)
    split. 1: slot2. 1: slot_rest. (* frame 416 *)
    split. 1: slot2. 1: slot_rest. (* frame 464 = next_out *)
    split. 1: slot2. 1: slot_rest. (* frame 536 = next_in *)
    split. 1: slot2. 1: slot_rest. (* frame 304 *)
    split. 1: slot2. 1: slot_rest. (* frame 392 *)
    split. 1: slot2. 1: slot_rest. (* frame 312 *)
    split. 1: slot2. 1: slot_rest. (* frame 368 = flush *)
    split. 1: slot2. 1: slot_rest. (* frame 360 = the state *)
    split. 1: slot2. 1: slot_rest. (* frame 504 *)
    split. 1: slot2. 1: slot_rest. (* hbuf's frame: the magic *)
    split. 1: slot2. 1: slot_rest. (* its description *)
    split. 1: slot2. 1: slot_rest. (* inflate's pc *)
    (*     speed (             , round j7): `apply hbuf_u8ro; [A | A | slot ..]` as one sentence per goal, the same tactic
       on the same goal (A = Z.div_mod_to_equations; lia) *)
    apply hbuf_u8ro.
    1: (Z.div_mod_to_equations; lia).
    1: (Z.div_mod_to_equations; lia).
    (* `all: slot.` one goal per sentence, last goal first (      j8: 8 goals, 0.81-1.43 s each) *)
    8: slot. 7: slot. 6: slot. 5: slot.
    4: slot. 3: slot. 2: slot. 1: slot.
  Qed.

  Lemma ia_en2 :
    exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En1a.en_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw en_T) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SH /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (-2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw nin
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mode /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 14; 15; 16; 17; 24; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(FA + 304, 16); (FA + 360, 16); (FA + 392, 8); (FA + 416, 8); (FA + 464, 8); (FA + 488, 8);
                    (FA + 504, 8); (FA + 536, 8); (FA + 560, 8); (NF, 24); (SH, 8)] M M1
      /\ (forall x, M x <> None -> M1 x <> None)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 560) 8 NF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 488) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 416) 8 ((ZP + 24) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 464) 8 nout
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 536) 8 nin /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 304) 8 (ZP / 2 ^ 3 + 2147450880)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 392) 8 (ZP + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 312) 8 (ZP + 24)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 368) 8 flush /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 360) 8 S
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 504) 8 ((S + 8) / 2 ^ 3 + 2147450880)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 NF 8 1102416563 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (NF + 8) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_inflate_3
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (NF + 16) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 SH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_hbuf_sh.
  Proof using H9 H23 H18 H25 H19 Hfl HFA HNF HZP HS HZPa HSa HZA HZF Hmode Hnout Hnin DZF DSF DZS DNF DNZ DNS AmF AmN AmZ
              AmS ZZ ZS C64 C72 C56 CS0 CS8 C24 C0 WF WN WNs Rf Rn Rns Rz Rs Rzsh Rsh.
    pose proof (land7_mod ZP ltac:(lia)) as HZ7. rewrite HZPa in HZ7.
    pose proof (land7_mod S ltac:(lia)) as HS7. rewrite HSa in HS7.
    pose proof (shadow_of_range NF ltac:(lia)) as RN. unfold SHB in RN, H25.
    pose proof (LayoutA.shadow_apart_or NF 64 ZP 112 (NF + 56) AmN AmZ ltac:(lia)) as ANZ.
    pose proof (LayoutA.shadow_apart_or NF 64 S 7176 (NF + 56) AmN AmS ltac:(lia)) as ANS.
    unfold shadow_of, SHB in ANZ, ANS. rewrite Z.shiftr_div_pow2 in ANZ, ANS by lia.
    pose proof (LayoutA.shadow_apart_or NF 64 FA 568 NF AmN AmF ltac:(lia)) as ANF.
    pose proof (LayoutA.shadow_apart_or NF 64 NF 64 NF AmN AmN ltac:(lia)) as ANN.
    assert (ESH : SH = NF / 2 ^ 3 + 2147450880) by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    unfold HEAD, SYNC in Hmode.
    let hide H := (let T := type of H in change (lhd T) in H) in
    hide DZF; hide DSF; hide DZS; hide DNF; hide DNZ; hide DNS; hide ANZ; hide ANS; hide ANF; hide ANN.
    unfold en_H, en_T. symex_pc_lit.
    (* b2, both image: 21 branches, all taken: strm <> 0, strm aligned (UBSan), zalloc's shadow, zalloc <> 0, zfree's
       shadow, zfree <> 0, state's shadow, state <> 0, state aligned (UBSan), its first cell's shadow, state->strm =
       strm, mode's shadow, HEAD <= mode <= SYNC, next_out's shadow, next_out <> 0, next_in's shadow, next_in <> 0,
       state's shadow again, state <> 0 (UBSan), state aligned (UBSan), mode's shadow again. 14 read entries: the six
       repeated loads (the state's shadow and the state again, frame 360 twice, mode's shadow and mode again,
       frame 392) are known reads or hit the walk's own stores *)
    symexF_open s6a_segs (CFG [] [] [] [(addr! (AddrAU.f_inflate + 0x2b4))] []) 200%nat
      [true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true;
       true; true; true]
      [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat)]
      [(9, EVar 32%nat); (27, EVar 33%nat); (18, EVar 34%nat); (21, ELit 2147450880); (19, EVar 41%nat)]
      [(32%nat, 2^47); (33%nat, 2^47); (34%nat, 2^47); (35%nat, 2^64); (36%nat, 2^64); (37%nat, 2^47);
       (38%nat, 2^32); (39%nat, 2^64); (40%nat, 2^64); (41%nat, 7)]
      NoRegions [FA; NF; ZP; ZA; ZF; S; mode; nout; nin; flush]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0xac))) M s6a_rom) R1 HR Hfr Hms.
    6: sfo_acc_e. 48: try first [acc_fast | symexF_acc]. 47: try first [acc_fast | symexF_acc]. 46: try first [acc_fast | symexF_acc]. 45: try first [acc_fast | symexF_acc]. 44: try first [acc_fast | symexF_acc]. 43: try first [acc_fast | symexF_acc]. 42: try first [acc_fast | symexF_acc]. 41: try first [acc_fast | symexF_acc]. 40: try first [acc_fast | symexF_acc]. 39: try first [acc_fast | symexF_acc]. 38: try first [acc_fast | symexF_acc]. 37: try first [acc_fast | symexF_acc]. 36: try first [acc_fast | symexF_acc]. 35: try first [acc_fast | symexF_acc]. 34: try first [acc_fast | symexF_acc]. 33: try first [acc_fast | symexF_acc]. 32: try first [acc_fast | symexF_acc]. 31: try first [acc_fast | symexF_acc]. 30: try first [acc_fast | symexF_acc]. 29: try first [acc_fast | symexF_acc]. 28: try first [acc_fast | symexF_acc]. 27: try first [acc_fast | symexF_acc]. 26: try first [acc_fast | symexF_acc]. 25: try first [acc_fast | symexF_acc]. 24: try first [acc_fast | symexF_acc]. 23: try first [acc_fast | symexF_acc]. 22: try first [acc_fast | symexF_acc]. 21: try first [acc_fast | symexF_acc]. 20: try first [acc_fast | symexF_acc]. 19: try first [acc_fast | symexF_acc]. 18: try first [acc_fast | symexF_acc]. 17: try first [acc_fast | symexF_acc]. 16: try first [acc_fast | symexF_acc]. 15: try first [acc_fast | symexF_acc]. 14: try first [acc_fast | symexF_acc]. 13: try first [acc_fast | symexF_acc]. 12: try first [acc_fast | symexF_acc]. 11: try first [acc_fast | symexF_acc]. 10: try first [acc_fast | symexF_acc]. 9: try first [acc_fast | symexF_acc]. 8: try first [acc_fast | symexF_acc]. 7: try first [acc_fast | symexF_acc]. 6: try first [acc_fast | symexF_acc]. 5: sfo_sok_e. 38: sfo_sok_r. 37: sfo_sok_r. 36: sfo_sok_r. 35: sfo_sok_r. 34: sfo_sok_r. 33: sfo_sok_r. 32: sfo_sok_r. 31: sfo_sok_r. 30: sfo_sok_r. 29: sfo_sok_r. 28: sfo_sok_r. 27: sfo_sok_r. 26: sfo_sok_r. 25: sfo_sok_r. 24: sfo_sok_r. 23: sfo_sok_r. 22: sfo_sok_r. 21: sfo_sok_r. 20: sfo_sok_r. 19: sfo_sok_r. 18: sfo_sok_r. 17: sfo_sok_r. 16: sfo_sok_r. 15: sfo_sok_r. 14: sfo_sok_r. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 62: symex_auto. 61: symex_auto. 60: symex_auto. 59: symex_auto. 58: symex_auto. 57: symex_auto. 56: symex_auto. 55: symex_auto. 54: symex_auto. 53: symex_auto. 52: symex_auto. 51: symex_auto. 50: symex_auto. 49: symex_auto. 48: symex_auto. 47: symex_auto. 46: symex_auto. 45: symex_auto. 44: symex_auto. 43: symex_auto. 42: symex_auto. 41: symex_auto. 40: symex_auto. 39: symex_auto. 38: symex_auto. 37: symex_auto. 36: symex_auto. 35: symex_auto. 34: symex_auto. 33: symex_auto. 32: symex_auto. 31: symex_auto. 30: symex_auto. 29: symex_auto. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
    all: rewrite ?HZ7, ?HS7.
    all: try sh_rd.
    (*     speed (             ,       j2): `all: try sh_sep.` per goal range, highest goals first (a closure never renumbers
       the goals below it); then `side` only on the five goals it closes (#3 #4 #9 #10 #12 of 22) and `divside` only on the
       sixteen it closes, in the original goal order: the same closers on the same goals as `all: try side. all: try divside.`
       minus the attempts that failed (side 16 x ~3 s; divside 121 s on the main walk goal, which keeps going unchanged). *)
    26-36: try sh_sep.
    22-25: try sh_sep.
    16-21: try sh_sep.
    13-15: try sh_sep.
    10-12: try sh_sep.
    4-9: try sh_sep.
    1-3: try sh_sep.
    1: divside.
    1: divside.
    1: side.
    1: side.
    1: divside.
    1: divside.
    1: divside.
    1: divside.
    1: side.
    1: side.
    1: divside.
    1: side.
    1: divside.
    1: divside.
    1: divside.
    1: divside.
    1: divside.
    1: divside.
    1: divside.
    1: divside.
    1: divside.
    all: lazymatch goal with |- context [mstepsF] => idtac | |- ?G => idtac "LEFT-EN2" G end.
    exists R1. eexists. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-EN2" T end; fail]|].
    exact (ia_en2_post HZ7 HS7 RN ANZ ANS ANF ANN ESH R1 HR Hfr Hinv Hms).
  Qed.
End En2.
End FXG.
