(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.DiagIoA (unit-d,           ;           s2): proofs of ZL2W/DiagIoIfaceA's I/O twins at the RT ASan image,
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
    from the carried A world's machine walks (W5A/A/X_openw's open_walkA / open_walkB_ok / open_walkB_err, X_close's
    close_walkA / close_walkB, I_readw / I_readw2's read walks), for EVERY response the node's decoder accepts. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.SysStep Asan.Lib.ImageA Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_openw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_open.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_close.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_readw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_readw2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_read.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DiagIoIfaceA.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.


Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof. intros k x r Hk H. exists (x / k)%Z. rewrite <- H. apply Z.div_mod. lia. Qed.
Local Ltac zlit x := lazymatch x with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end.
Local Ltac zget_mod t :=
  lazymatch type of t with
  | (?x mod ?k = ?r)%Z => let H' := fresh "Hzm" in pose proof t as H'
  | ?A /\ ?B => first [ zget_mod constr:(proj1 t) | zget_mod constr:(proj2 t) ]
  end.
Local Ltac zhide :=
  repeat match goal with
  | H : context [(?x mod ?k)%Z] |- _ => zlit x; zlit k; let v := eval cbv in (x mod k)%Z in change (x mod k)%Z with v in H
  end;
  repeat match goal with
  | H : (?x mod ?k = ?r)%Z |- _ =>
      let q := fresh "zq" in let Hq := fresh "Hzq" in
      destruct (zal_ex k x r (eq_refl : (0 < k)%Z) H) as [q Hq]; change (zal k x r) in H
  | H : context [(?x mod ?k = ?r)%Z] |- _ =>
      lazymatch type of H with (_ mod _ = _)%Z => fail | _ => idtac end;
      (try zget_mod H); change (x mod k = r)%Z with (zal k x r) in H
  end;
  repeat match goal with
  | H : context [(2 ^ ?k)%Z] |- _ => let T := type of H in zify_arith_prop T;
      let v := eval cbv in (2 ^ k)%Z in lazymatch v with Zpos _ => change (2 ^ k)%Z with v in H end
  end.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call asegs m mm MU WM end end.


(** musl's close for an error answer: EINTR returns 0, any other errno is stored and -1 returned (the A world
    walked only the 0 answer, X_close.close_walkB). *)
Lemma close_walkB_err : forall (sp e : Z) (ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : word -> option byte) (lo : Z) junk (errv : word),
  stk asegs m lo (sp + -16) -> SEGTOP_A <= lo -> lo + 128 <= sp -> sp < 2^64 -> 1 <= e <= 4095 ->
  rw_cells asegs m (sp + -16) [CB 8 junk; C8 ra] -> rw_cells asegs m (bv_unsigned tp + -164) [C4 errv] ->
  164 <= bv_unsigned tp -> (bv_unsigned tp + -164 + 4 <= lo \/ sp <= bv_unsigned tp + -164) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (v : word) (m' : word -> option byte),
                 (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) F' (fc' : fcsr0),
                 ms' = MS (mkR ra (Z_to_bv 64 sp) gp tp t0' t1' t2' s0 s1 v a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc' None m' (seg_rom asegs))
                 /\ munch [(sp + -32, sp + -16); (bv_unsigned tp + -164, bv_unsigned tp + -164 + 4)] m m'
                 /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo sp)
    (MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_close + 0x2c)%Z)) (Z_to_bv 64 (sp + -16)) gp tp t0 t1 t2 s0 s1
             (Z_to_bv 64 (- e)) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
             (Z_to_bv 64 0) (Z_to_bv 64 57) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (symaddr (Symbols.Asan.s___syscall_cp_c + 0x20)%Z)) fc None m (seg_rom asegs)).
Proof.
  intros until errv. intros ST LO0 LO UT He FR ERR TP TPS MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(sp + -32, sp + -16); (bv_unsigned tp + -164, bv_unsigned tp + -164 + 4)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp + -16)) = sp + -16) by (apply unsigned_lit; lia).
  assert (EE : bv_unsigned (Z_to_bv 64 (- e)) = 2^64 - e) by (rewrite unsigned_lit_wrap; Z.div_mod_to_equations; lia).
  assert (ES : bv_swrap 32 (2^64 - e + 0) = - e).
  { rewrite Z.add_0_r. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
    replace (2^64 - e + 2^31) with ((2^31 - e) + 2^32 * 2^32) by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia. }
  zhide.
  step. step. rewrite EE, ES.
  step. step.
  assert (SL : v_sltiu (Z_to_bv 64 (- e + 4)) 1 = Z_to_bv 64 (if e =? 4 then 1 else 0)).
  { rewrite v_sltiu_b2z. rewrite unsigned_lit_wrap. change (bv_wrap 64 1) with 1.
    destruct (Z.eqb_spec e 4) as [->|N4]; [reflexivity|].
    replace ((- e + 4) mod 2^64 <? 1) with false; [reflexivity|]. symmetry. apply Z.ltb_ge.
    destruct (Z_lt_le_dec e 4); [rewrite Z.mod_small by lia; lia|].
    replace (- e + 4) with ((2^64 - e + 4) + (-1) * 2^64) by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia. }
  rewrite SL.
  destruct (Z.eqb_spec e 4) as [E4|N4].
  - subst e. do 5 step. rewrite Z.land_0_l.
    step. if_true.
    do 5 step.
    release_frame FR ST sp.
    apply evt_done. eexists. eexists. split.
    { do 16 eexists. reflexivity. }
    split; [intros x _; reflexivity|]. split; [exact WM|]. split; [exact MI|].
    replace (sp + -16 + 16) with sp in ST by lia. exact ST.
  - do 5 step.
    change 18446744073709551615 with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia. rewrite EE.
    rewrite (Z.mod_small (2^64 - e)) by lia.
    step.
    assert (LT : bv_ltu (Z_to_bv 64 (2 ^ 64 - e)) (Z_to_bv 64 (-4095)) = false)
      by (unfold bv_ltu; rewrite !unsigned_lit_wrap; apply Z.ltb_ge; Z.div_mod_to_equations; lia).
    rewrite LT; cbv iota beta.
    carve_frame 16%nat ST.
    step. step. change (Z_to_le_bytes 8 773296) with (le8 (Z_to_bv 64 773296)). mem_after_store.
    do 6 step. do 5 step.
    release_frame FR0 ST (sp + -16).
    do 4 step.
    release_frame FR ST sp.
    step.
    apply evt_done. eexists. eexists. split.
    { do 16 eexists. reflexivity. }
    split; [intros x Hx; apply MU; cbn [outside] in *; intuition lia|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

Section DiagIoA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AF_ICPT : forall Σ m, ART RT Σ m -> icpt_consts m.
Hypothesis RIP : rip_stmt.
Context {St : Type}.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, TP_A, ERRNO_A, SSP_GUARD, g_read_stage in *; lia.

Theorem open_implA_ok : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceA.open_implA
  RT St.
Proof using AF.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceA.open_implA.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st path s lo
    Ha0 Ha1 HB HNZ ST LO SPW (errv & ERR0) (g & G1 & G2) ART0 MI0 HTP HSEP.
  subst a0 a1 tp. unfold TP_A in *.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (SEG : SEGTOP_A <= lo) by ul.
  assert (UTOPsp : usp <= 2^47).
  { pose proof (wr_at_below asegs m lo (usp - lo) MI0 (stk_wr m lo usp lo (usp - lo) ST ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)).
    unfold UTOP in *. lia. }
  assert (EE : errno_cell (Z_to_bv 64 0x5fa550) = 0x5fa4ac) by (unfold errno_cell; rewrite unsigned_lit by lia; reflexivity).
  rewrite EE in ERR0 |- *.
  rewrite ESP at 1.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.implM_sys.
  eapply evt_mono; [exact (open_walkA usp path ra gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                             s10 s11 t3 t4 t5 t6 F fc m lo g ST SEG LO ltac:(lia) G1 G2 MI0)|].
  intros ms1 (m1 & junk & -> & MU1 & WM1 & MI1 & FR1 & ST1).
  assert (HB1 : bytes_at asegs m1 path (s ++ [Z_to_bv 8 0])).
  { apply (bytes_at_agree asegs m m1 _ _ HB). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn.
    rewrite length_app in Hx. cbn [length] in Hx. split; [lia| exact I]. }
  assert (ERR1 : rw_cells asegs m1 (bv_unsigned (Z_to_bv 64 0x5fa550) + -164) [C4 errv]).
  { rewrite unsigned_lit by lia. apply (rw_cells_agree asegs m m1 _ _ ERR0); [| exact WM1].
    apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn in Hx |- *. split; [ul| exact I]. }
  assert (G2' : ro_cells asegs m1 SSP_GUARD [C8 g]).
  { apply (ro_cells_agree asegs m m1 _ _ G2). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn in Hx |- *. split; [ul| exact I]. }
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 128) ART0); [lia| | exact WM1].
    intros a Ha. rewrite (MU1 a); [reflexivity|]. cbn. split; [intros Hin; apply Ha; left; unfold USTACK_TOP in *; lia| exact I]. }
  split.
  - cbn [at_node]. split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|].
    split; [exact HNZ|]. split; [reflexivity|].
    pose proof (bytes_at_bound asegs m1 path _ HB1) as BB. rewrite length_app in BB. cbn [length] in BB.
    cbn [ms_regs ms_mem areg]. rewrite unsigned_lit by lia. split; [exact HB1|].
    (*          (v6 NOpenR at_node): the name lies below the task top (bytes in the image or the stack) *)
    assert (NE : s ++ [Z_to_bv 8 0] <> []).
    { intros E. apply (f_equal (@length byte)) in E. rewrite length_app in E. cbn [length] in E. lia. }
    pose proof (bytes_at_below asegs m1 path _ MI1 HB1 NE) as BU. rewrite length_app in BU. cbn [length] in BU.
    unfold UTOP in BU. lia.
  - intros rsp r Hdec. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_open
    in Hdec.
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_plain_Some in Hdec.
    destruct r as [e|v].
    + destruct Hdec as [-> He].
      change (nret ?x ?y) with (nretA x y).
      unfold efferr, eff0, errno_ret. rewrite nretA_MSsvc, mkR_set_a0, pc_93368.
      eapply evt_mono; [exact (open_walkB_err usp path e ra gp (Z_to_bv 64 0x5fa550) t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 lo g errv junk ST1 SEG LO ltac:(lia) He FR1 G2' ERR1
                                 ltac:(rewrite unsigned_lit; lia) ltac:(rewrite unsigned_lit by lia; lia) MI1)|].
      intros ms3 (m2 & RS & MU2 & WM2 & MI2 & ERR2 & ST2).
      rewrite unsigned_lit in MU2, ERR2 by lia.
      assert (ART2 : ART RT Σ m2).
      { apply (af_frame RT AF Σ m m2 (usp - 128) ART0); [lia| | exact (wmono_trans asegs m m1 m2 WM1 WM2)].
        intros a Ha. rewrite (MU2 a), (MU1 a); [reflexivity| |].
        - cbn. split; [intros Hin; apply Ha; left; unfold USTACK_TOP in *; lia| exact I].
        - cbn. split; [intros Hin; apply Ha; left; unfold USTACK_TOP in *; lia|]. split; [| exact I].
          intros Hin. apply Ha. right; left. apply client_static_intro. lia. }
      split; [reflexivity|]. exists m2.
      split; [rewrite ESP; exact RS|].
      split; [| exact ERR2].
      split; [exact ART2|]. split; [exact MI2|]. split; [exact (wmono_trans asegs m m1 m2 WM1 WM2)|].
      split; [exact ST2|].
      apply (munch_merge [(usp - 96, usp)] [(usp + -112, usp + -96); (0x5fa4ac, 0x5fa4ac + 4)] _ m m1 m2 MU1 MU2).
      intros x Hx. cbn in Hx |- *. intuition lia.
    + destruct Hdec as (-> & Hok & Hv). apply andb_prop in Hok. destruct Hok as (Hok1 & Hok2).
      apply Z.leb_le in Hok1. apply Z.leb_le in Hok2.
      change (nret ?x ?y) with (nretA x y).
      unfold eff0. rewrite nretA_MSsvc, mkR_set_a0, pc_93368.
      eapply evt_mono; [exact (open_walkB_ok usp path v ra gp (Z_to_bv 64 0x5fa550) t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 lo g junk ST1 SEG LO ltac:(lia) ltac:(lia) FR1 G2' MI1)|].
      intros ms3 (RS & ST2).
      split; [reflexivity|]. exists m1.
      split; [rewrite ESP; exact RS|].
      split; [exact ART1|]. split; [exact MI1|]. split; [exact WM1|]. split; [exact ST2|].
      intros x Hx. apply MU1. cbn in Hx |- *. intuition lia.
Qed.

Theorem close_implA_ok :
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceA.close_implA RT St.
Proof using AF.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceA.close_implA.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st fd lo
    Ha0 Hfd ST LO SPW (errv & ERR0) HTP ART0 MI0.
  subst a0 tp. unfold TP_A in *.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (SEG : SEGTOP_A <= lo) by ul.
  assert (UTOPsp : usp <= 2^47).
  { pose proof (wr_at_below asegs m lo (usp - lo) MI0 (stk_wr m lo usp lo (usp - lo) ST ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)).
    unfold UTOP in *. lia. }
  assert (EE : errno_cell (Z_to_bv 64 0x5fa550) = 0x5fa4ac) by (unfold errno_cell; rewrite unsigned_lit by lia; reflexivity).
  rewrite EE in ERR0 |- *.
  rewrite ESP at 1.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.implM_sys.
  eapply evt_mono; [exact (close_walkA usp fd ra gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                             s9 s10 s11 t3 t4 t5 t6 F fc m lo ST SEG LO ltac:(lia) ltac:(lia) MI0)|].
  intros ms1 (m1 & junk & -> & MU1 & WM1 & MI1 & FR1 & ST1).
  assert (ERR1 : rw_cells asegs m1 (bv_unsigned (Z_to_bv 64 0x5fa550) + -164) [C4 errv]).
  { rewrite unsigned_lit by lia. apply (rw_cells_agree asegs m m1 _ _ ERR0); [| exact WM1].
    apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn in Hx |- *. split; [ul| exact I]. }
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 128) ART0); [lia| | exact WM1].
    intros a Ha. rewrite (MU1 a); [reflexivity|]. cbn. split; [intros Hin; apply Ha; left; unfold USTACK_TOP in *; lia| exact I]. }
  split.
  - cbn [at_node]. split; [reflexivity|]. split; [lia| reflexivity].
  - intros rsp r Hdec. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_close
    in Hdec.
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_plain_Some in Hdec.
    destruct r as [e|v].
    + destruct Hdec as [-> He].
      change (nret ?x ?y) with (nretA x y).
      unfold efferr, eff0, errno_ret. rewrite nretA_MSsvc, mkR_set_a0, pc_93368.
      eapply evt_mono; [exact (close_walkB_err usp e ra gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3 t4 t5 t6 F fc m1 lo junk errv ST1 SEG LO ltac:(lia) He FR1 ERR1
                                 ltac:(rewrite unsigned_lit; lia) ltac:(left; rewrite unsigned_lit by lia; ul) MI1)|].
      intros ms3 (v & m2 & RS & MU2 & WM2 & MI2 & ST2).
      rewrite unsigned_lit in MU2 by lia.
      assert (ART2 : ART RT Σ m2).
      { apply (af_frame RT AF Σ m m2 (usp - 128) ART0); [lia| | exact (wmono_trans asegs m m1 m2 WM1 WM2)].
        intros a Ha. rewrite (MU2 a), (MU1 a); [reflexivity| |].
        - cbn. split; [intros Hin; apply Ha; left; unfold USTACK_TOP in *; lia| exact I].
        - cbn. split; [intros Hin; apply Ha; left; unfold USTACK_TOP in *; lia|]. split; [| exact I].
          intros Hin. apply Ha. right; left. apply client_static_intro. lia. }
      split; [reflexivity|]. exists v, m2.
      split; [rewrite ESP; exact RS|].
      split; [exact ART2|]. split; [exact MI2|]. split; [exact (wmono_trans asegs m m1 m2 WM1 WM2)|].
      split; [exact ST2|].
      apply (munch_merge [(usp + -16, usp)] [(usp + -32, usp + -16); (0x5fa4ac, 0x5fa4ac + 4)] _ m m1 m2 MU1 MU2).
      intros x Hx. cbn in Hx |- *. intuition lia.
    + destruct Hdec as (-> & Hok & Hv). cbv beta in Hok. apply Z.eqb_eq in Hok. subst v.
      change (nret ?x ?y) with (nretA x y).
      unfold eff0. rewrite nretA_MSsvc, mkR_set_a0, pc_93368.
      eapply evt_mono; [exact (close_walkB usp ra gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3 t4 t5 t6 F fc m1 lo junk ST1 SEG LO ltac:(lia) FR1 MI1)|].
      intros ms3 (RS & ST2).
      split; [reflexivity|]. exists (Z_to_bv 64 0), m1.
      split; [rewrite ESP; exact RS|].
      split; [exact ART1|]. split; [exact MI1|]. split; [exact WM1|]. split; [exact ST2|].
      intros x Hx. apply MU1. cbn in Hx |- *. intuition lia.
Qed.

Theorem read_implA_ok : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceA.read_implA
  RT St.
Proof using AF AF_ICPT RIP.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceA.read_implA.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st fd count lo
    Ha0 Ha1 Ha2 Hfd Hcnt CHK (errv & ERR0) HTP ART0 MI0 CALL.
  subst a0 a1 a2 tp. unfold TP_A in *.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  destruct (AF_ICPT Σ m ART0) as (AI & RR & M2S & ACCP & _).
  destruct CHK as (CHKa & CHKcl & CHKwr).
  assert (ACC112 : acc asegs m g_read_stage 112).
  { apply (af_acc_static RT AF Σ m _ 112 ART0); [ul|]. intros i Hi. split; [apply stage_static; lia| unfold g_read_stage; lia]. }
  pose proof (stage_words m ACCP ACC112) as SW.
  assert (EE : errno_cell (Z_to_bv 64 0x5fa550) = 0x5fa4ac) by (unfold errno_cell; rewrite unsigned_lit by lia; reflexivity).
  rewrite EE in ERR0 |- *.
  assert (LO0 : 0x7fff7f800000 <= lo) by ul.
  rewrite ESP at 1.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.implM_sys.
  eapply evt_mono; [exact (read_walkA usp fd count ra gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                             s10 s11 t3 t4 t5 t6 F fc m lo ST LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) RR AI MI0)|].
  intros ms1 (m1 & junk & junk1 & -> & MU1 & WM1 & MI1 & FRb & FRt & FRr & ST1).
  assert (WR1 : wr_at asegs m1 g_read_stage count) by exact (wr_at_transport asegs m m1 _ _ CHKwr WM1).
  split.
  - cbn [at_node]. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [lia|]. split; [ul| exact WR1].
  - intros rsp r Hdec0. assert (C0 : 0 <= count) by lia.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_read_Some
      g_read_stage count rsp r C0 Hdec0) as Hdec. clear Hdec0.
    destruct r as [e|bs].
    + destruct Hdec as [-> He].
      change (nret ?x ?y) with (nretA x y).
      unfold efferr, eff0, errno_ret. rewrite nretA_MSsvc, mkR_set_a0, pc_93368.
      assert (ERR1 : rw_cells asegs m1 0x5fa4ac [C4 errv]).
      { apply (rw_cells_agree asegs m m1 _ _ ERR0); [| exact WM1].
        apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn in Hx |- *. split; [ul| exact I]. }
      eapply evt_mono; [exact (read_walkB_err usp fd count e ra gp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1
                                 lo junk junk1 errv ST1 LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) He ERR1 FRr FRb FRt MI1)|].
      intros ms3 (m3 & RS & MU3 & WM3 & MI3 & ERR3 & ST3).
      assert (MUT : munch [(usp - 2144, usp); (0x5fa4ac, (symaddr (Symbols.Asan.s_builtin_tls + 0x28)%Z))] m m3).
      { apply (munch_merge [(usp - 2144, usp)] [(usp + -2144, usp); (0x5fa4ac, (symaddr (Symbols.Asan.s_builtin_tls + 0x28)%Z))] _ m m1 m3 MU1 MU3).
        intros x Hx. cbn in Hx |- *. intuition lia. }
      assert (WMT : wmono asegs m m3) by exact (wmono_trans asegs m m1 m3 WM1 WM3).
      split; [reflexivity|]. exists m3.
      split; [split; [| split; [exact MI3| split; [exact WMT| exact ST3]]]|].
      { apply (af_frame RT AF Σ m m3 (usp - 2304) ART0); [ul| | exact WMT].
        intros a Ha. apply MUT. cbn. split; [intros Hin; apply Ha; left; ul|]. split; [| exact I].
        intros Hin. apply Ha. right; left. apply client_static_intro. lia. }
      split.
      { rewrite ESP. destruct RS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
        do 15 eexists. reflexivity. }
      intros a Ha Hout. apply MUT. cbn in Hout |- *. split; [| exact Hout].
      destruct (aclient_split RT AF Σ m usp _ ART0 Ha); ul.
    + destruct Hdec as [-> Hlen].
      set (r := Z.of_nat (length bs)) in *.
      assert (Hr : 0 <= r <= count) by lia.
      set (m2 := write_to_mem m1 (wa g_read_stage) bs).
      change (nret ?x ?y) with (nretA x y).
      assert (EQ : nretA (MSsvc (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_read + 0x28)%Z)) (Z_to_bv 64 (usp + -2144)) gp (Z_to_bv 64 0x5fa550) t0 t1 t2 (Z_to_bv 64 usp)
                       (Z_to_bv 64 g_read_stage) (Z_to_bv 64 fd) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 count) (Z_to_bv 64 0)
                       (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 63) (Z_to_bv 64 count) (Z_to_bv 64 fd) (Z_to_bv 64 1)
                       s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (symaddr (Symbols.Asan.s___syscall_cp_c + 0x1c)%Z)) (Z_to_bv 64 63) fc None m1 (seg_rom asegs))
                    (mkEffect (Z_to_bv 64 r) (delivered_writes (Z_to_bv 64 g_read_stage) bs) [])
                 = MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_read + 0x28)%Z)) (Z_to_bv 64 (usp + -2144)) gp (Z_to_bv 64 0x5fa550) t0 t1 t2 (Z_to_bv 64 usp)
                        (Z_to_bv 64 g_read_stage) (Z_to_bv 64 r) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 count) (Z_to_bv 64 0)
                        (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 63) (Z_to_bv 64 count) (Z_to_bv 64 fd) (Z_to_bv 64 1)
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (symaddr (Symbols.Asan.s___syscall_cp_c + 0x20)%Z)) fc None m2 (seg_rom asegs)).
      { rewrite nretA_MSsvc_w, mkR_set_a0, pc_93368, apply_mem_delivered. reflexivity. }
      rewrite EQ. clear EQ.
      assert (BS2 : bytes_at asegs m2 g_read_stage bs) by (apply bytes_at_write_same; ul).
      assert (MU2 : munch [(g_read_stage, g_read_stage + r)] m1 m2).
      { apply munch_write; [apply munch_refl| ul| ul|]. unfold inside. cbn. lia. }
      assert (WM2 : wmono asegs m1 m2) by (apply wmono_write, wmono_refl).
      assert (MI2 : mem_inv asegs m2).
      { apply mem_inv_store; [exact MI1|]. rewrite <- (Z.add_0_r g_read_stage). apply (wr_at_store_ok asegs m1 _ count 0 _ WR1); lia. }
      assert (MU12 : munch [(usp - 2144, usp); (g_read_stage, g_read_stage + r)] m m2).
      { apply (munch_merge [(usp - 2144, usp)] [(g_read_stage, g_read_stage + r)] _ m m1 m2 MU1 MU2).
        intros x Hx. cbn in Hx |- *. intuition lia. }
      assert (WM12 : wmono asegs m m2) by exact (wmono_trans asegs m m1 m2 WM1 WM2).
      assert (FIN : forall m3 (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
        munch [(usp + -2208, usp)] m2 m3 -> wmono asegs m2 m3 -> mem_inv asegs m3 -> stk asegs m3 lo usp ->
        st = st /\ exists m' : mem, rt_after RT Σ usp lo m m'
          /\ ret_st ra sp gp (Z_to_bv 64 0x5fa550) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 r) fc m'
               (MS (mkR ra (Z_to_bv 64 usp) gp (Z_to_bv 64 0x5fa550) t0' t1' t2' s0 s1 (Z_to_bv 64 r) a1' a2' a3' a4' a5' a6' a7'
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m3 (seg_rom asegs))
          /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) usp [(g_read_stage, g_read_stage + r)] m m'
          /\ bytes_at asegs m' g_read_stage bs).
      { intros m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU3 WM3 MI3 ST3.
        assert (MUT : munch [(usp - 2208, usp); (g_read_stage, g_read_stage + r)] m m3).
        { apply (munch_merge _ [(usp + -2208, usp)] _ m m2 m3 MU12 MU3). intros x Hx. cbn in Hx |- *. intuition lia. }
        split; [reflexivity|]. exists m3.
        split; [split; [| split; [exact MI3| split; [exact (wmono_trans asegs m m2 m3 WM12 WM3)| exact ST3]]]|].
        { apply (af_frame RT AF Σ m m3 (usp - 2304) ART0); [ul| | exact (wmono_trans asegs m m2 m3 WM12 WM3)].
          intros a Ha. apply MUT. cbn. split; [intros Hin; apply Ha; left; ul|]. split; [| exact I].
          intros Hin. apply Ha. right; left. apply stage_static'. lia. }
        split; [rewrite ESP; do 15 eexists; reflexivity|].
        split.
        - intros a Ha Hout. apply MUT. cbn in Hout |- *. split; [| exact Hout].
          destruct (aclient_split RT AF Σ m usp _ ART0 Ha); ul.
        - apply (bytes_at_agree asegs m2 m3 _ _ BS2). apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn. ul. }
      assert (AG2 : agree_on (fun x => usp - 2144 <= x < usp) m1 m2) by (apply (agree_of_munch _ _ _ _ MU2); intros x Hx; cbn; ul).
      assert (AGS : agree_on (fun x => (symaddr (Symbols.Asan.Sec.s_got + 0x60)%Z) <= x < (symaddr Symbols.Asan.s__ZN6__asanL22sealed_shadow_reservedE) \/ SHB <= x < 0x10007fff8000) m m2).
      { apply (agree_of_munch _ _ _ _ MU12). intros x Hx. cbn. unfold SHB in Hx. split; [ul| split; [| exact I]]. ul. }
      pose proof (rw_cells_agree asegs m1 m2 _ _ FRr ltac:(apply (agree_sub _ _ _ _ AG2); intros x Hx; cbn in Hx; lia) WM2) as FRr2.
      pose proof (rw_cells_agree asegs m1 m2 _ _ FRb ltac:(apply (agree_sub _ _ _ _ AG2); intros x Hx; cbn in Hx; lia) WM2) as FRb2.
      pose proof (rw_cells_agree asegs m1 m2 _ _ FRt ltac:(apply (agree_sub _ _ _ _ AG2); intros x Hx; cbn in Hx; lia) WM2) as FRt2.
      assert (ST2 : stk asegs m2 lo (usp + -2144)) by (apply stk_write; [exact ST1| ul| ul]).
      assert (M2S2 : m2s_cells m2).
      { destruct M2S as (G1 & G2 & G3). split; [| split].
        - apply (rw_cells_agree asegs m m2 _ _ G1); [| exact WM12]. apply (agree_sub _ _ _ _ AGS). intros x Hx. cbn in Hx. lia.
        - apply (rw_cells_agree asegs m m2 _ _ G2); [| exact WM12]. apply (agree_sub _ _ _ _ AGS). intros x Hx. cbn in Hx. lia.
        - apply (rw_cells_agree asegs m m2 _ _ G3); [| exact WM12]. apply (agree_sub _ _ _ _ AGS). intros x Hx. cbn in Hx. lia. }
      assert (SW2 : ro_cells asegs m2 0x800b5378 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
      { apply (ro_cells_agree asegs m m2 _ _ SW). apply (agree_sub _ _ _ _ AGS). intros x Hx. cbn in Hx. unfold SHB. lia. }
      destruct (Z.eq_dec r 0) as [R0|R0]; [|destruct (Z_le_gt_dec r 64) as [R64|R64]].
      * assert (BS0 : bs = []) by (apply length_zero_iff_nil; unfold r in R0; lia). subst bs.
        eapply evt_mono; [exact (read_walkB_eof usp fd count ra gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                   t3 t4 t5 t6 F fc m2 lo junk junk1 ST2 LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) FRr2 FRb2 FRt2 MI2)|].
        intros ms3 ((t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->) & ST3).
        exact (FIN m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' (munch_refl _ _) (wmono_refl asegs _) MI2 ST3).
      * eapply evt_mono; [exact (read_walkB_qc usp fd count r ra gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                   t3 t4 t5 t6 F fc m2 lo junk junk1 ST2 LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(lia)
                                   M2S2 SW2 FRr2 FRb2 FRt2 MI2)|].
        intros ms3 ((t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->) & ST3).
        exact (FIN m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' (munch_refl _ _) (wmono_refl asegs _) MI2 ST3).
      * assert (ACC2 : acc asegs m2 g_read_stage r).
        { destruct (CHKa ltac:(lia)) as (ACCB & _).
          apply (acc_agree_sh m m2); [apply (acc_sub asegs m _ _ g_read_stage r ACCB); lia| ul| ul|].
          apply (agree_sub _ _ _ _ AGS). intros x Hx. right. exact Hx. }
        eapply evt_mono; [exact (read_walkB_rip RIP usp fd count r ra gp (Z_to_bv 64 0x5fa550) t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                                   s10 s11 t3 t4 t5 t6 F fc m2 lo junk junk1 ST2 LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(lia)
                                   M2S2 ACC2 FRr2 FRb2 FRt2 MI2)|].
        intros ms3 (m3 & (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->) & MU3 & WM3 & MI3 & ST3).
        exact (FIN m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU3 WM3 MI3 ST3).
Qed.

End DiagIoA.
