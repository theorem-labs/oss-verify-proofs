
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit Zg_sto_model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit Z_ukit Zg_defl_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* [comment removed for export] *)
Definition Z_STO_HEAD : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0xa8)%Z).
Definition Z_STO_LATCH : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0xa4)%Z).
Definition Z_STO_BREAK : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x370)%Z).
Definition Z_STO_LASTT : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x4b4)%Z).
Definition Z_STO_FILL : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x508)%Z).
Definition Z_STO_FIN2 : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x60c)%Z).
Definition Z_STO_EPI : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x750)%Z).
Definition Z_STO_TRAP : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x7b8)%Z).

(* [comment removed for export] *)
Definition sto_frame (flush : Z) (r : sregs) : list cell :=
  [C8 (wz flush);
   C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

(* [comment removed for export] *)
Lemma sto_c32 : forall flush, 0 <= flush <= 5 ->
  Z.b2z (0 <? flush mod 18446744073709551616) = (if flush =? 0 then 0 else 1).
Proof.
  intros flush H.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; reflexivity.
Qed.

Lemma sto_c48 : forall flush, 0 <= flush <= 5 ->
  Z.b2z ((flush + -4) mod 18446744073709551616 <? 1) = (if flush =? 4 then 1 else 0).
Proof.
  intros flush H.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; reflexivity.
Qed.

Lemma sto_c26 : forall flush, 0 <= flush <= 5 ->
  Z.b2z (0 <? (flush + -4) mod 18446744073709551616) = (if flush =? Z_FINISH then 0 else 1).
Proof.
  intros flush H.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; reflexivity.
Qed.

(* [comment removed for export] *)
Definition sto_W := slow_W.

(* [comment removed for export] *)
Definition stoR (L : dlay) (flush ai0 lz : Z) (r : sregs) (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz lz)
      x20 (wz (dl_As L + 5928)) (wz (if flush =? 4 then 1 else 0)) (wz ai0) (wz 32768) (wz (if flush =? 0 then 0 else 1)) (wz 65535) (wz 65534) x28 x29 x30 x31.

(* [comment removed for export] *)
Record sto_ctx (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkStoCtx {
  tc_lo : lo <= bv_unsigned (r_sp r) - Z_STORED_STACK;
  tc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  tc_lay : dlay_ok L;
  tc_bel : dlay_below L lo (bv_unsigned (r_sp r));
  tc_io : dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo;
  tc_din : din me L inp }.

(* [comment removed for export] *)
Definition STOINV (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells usegs m (bv_unsigned (r_sp r) + -112) (sto_frame flush r)
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -112)
  /\ munch (sto_W L rest0 lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.

(* [comment removed for export] *)

(* [comment removed for export] *)
Definition TK (L : dlay) (flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINV L flush rest0 lo r me X m' ->
    evt usegs Q (MS (stoR L flush ai0 lz r y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom usegs)).

(* [comment removed for export] *)
Definition TK10 (L : dlay) (flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (v : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINV L flush rest0 lo r me X m' ->
    evt usegs Q (MS (stoR L flush ai0 lz r y1 y5 y6 y7 y9 (wz v) y11 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom usegs)).

(* [comment removed for export] *)
Definition TK11 (L : dlay) (flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINV L flush rest0 lo r me X m' ->
    evt usegs Q (MS (stoR L flush ai0 lz r y1 y5 y6 y7 y9 y10 (wz (ds_strstart X)) y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom usegs)).

Section KIT.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctx L inp rest0 lo r me.

(* [comment removed for export] *)
Lemma sto_din : forall m, munch (sto_W L rest0 lo r) me m -> din m L inp.
Proof using CTX.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO DIN]. unfold Z_STORED_STACK in LOsp. unfold din in *.
  destruct DIN as [E|DIN]; [left; exact E| right].
  eapply bytes_at_transport; [exact DIN| exact MU|]. unfold sto_W, slow_W. cbn [disjoint_from]. rewrite zb8_length.
  din_W_sep IO BEL.
Qed.

(* [comment removed for export] *)
Lemma sto_epi : forall (lz : Z) (dF : deflate_state) (code : Z),
  TK10 L flush ai0 lz rest0 lo r F fc me (slow_post_gen r F fc L dF code inp rest0 lo me) Z_STO_EPI code dF.
Proof using CTX.
  intros lz dF code. unfold TK10. intros until m'. intros (DR & DOUT & _ & FR & STK & MU & WM & MI). unfold sto_frame in FR. unfold Z_STO_EPI, stoR.
  pose proof (sto_din m' MU) as DIN. unfold sto_W, slow_W in MU.
  pose proof (tc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  do 13 zs.
  release_frame FR STK (bv_unsigned (r_sp r)). zs. zs.
  apply evt_done. unfold slow_post_gen. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact DIN| exact DOUT].
Qed.
Definition Z_STO_EPIBU : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x748)%Z).

(* 1.4: li a1,8; sw a1,16(s7) (s->bi_used = 8, a junk cell); j epi *)
Lemma sto_epi_bu : forall (lz : Z) (dF : deflate_state) (code : Z),
  TK10 L flush ai0 lz rest0 lo r F fc me (slow_post_gen r F fc L dF code inp rest0 lo me) Z_STO_EPIBU code dF.
Proof using CTX.
  intros lz dF code. pose proof (sto_epi lz dF code) as E. unfold TK10 in E |- *. intros until m'. intros INV.
  pose proof INV as (DR & DOUT & RM & FR & STK & MU & WM & MI). unfold sto_frame in FR. unfold Z_STO_EPIBU, stoR.
  pose proof (tc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY.
  pose proof (tc_bel _ _ _ _ _ _ CTX) as BEL. below_open BEL. pose proof (tc_io _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_open IO'.
  open_DST ST. open_D GD. unfold sto_W, slow_W in MU.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
  zs. zs. name_mem mB.
  unfold stoR in E. eapply E.
  tr_groups MUf WMf.
  split; [split; [first [exact ZS| eapply dzs_munch; [exact ZS| exact MUf| exact WMf| cbn [disjoint_from]; slia]]|]|].
  { constructor; [exact GA| exact GB| exact GC| eexists _, _, _, _, _; unfold dsD_cells; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY]. }
  split; [first [exact DOUT| eapply (dout_munch _ m' mB); [exact DOUT| exact RM| exact MUf| exact WMf| cbn [disjoint_from]; slia]]|].
  split; [exact RM|]. split; [unfold sto_frame; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
Qed.
End KIT.
