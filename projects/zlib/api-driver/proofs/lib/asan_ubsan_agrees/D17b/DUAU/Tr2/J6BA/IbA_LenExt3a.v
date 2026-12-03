(*            (shared C5               , rules                ):                                  ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 3 border Require(s) re-pointed at the twin's D17b/ texts, 6 line(s) changed; nothing else differs *)
(* b2 (                ), seat of             ,             the both image's edition of                     (ASan text md5         , first 8): a length symbol's extra bits over the walk's relation, a MIDDLE text re-made over the both texts                        (lx_entry, lx_add), IbA_LenExt1b (lx_ret_null), IbA_LenExt2a (lx_loop) and b3's                                ; no machine step of its own. BARE heads. THE STATEMENTS ARE RE-STATED (rows:                          , section 4). What differs from the ASan text: (1) ds_lxA's premises at the op dispatch ls_E are what                                 /       's IbA_LenSa.dist_entryA give: op in a1 (x11), a7 (x17) = NF + 32, t3 (x28) = 2, the cells (S + 108) = length, (FA + 376) = left, (FA + 272) = &length's shadow address (the ASan text: op in a0, &length's shadow address in s4, put's spill in frame 296 with its bound, left in frame 392); (2) lxA_post, what the distance code dist_S (+ 0x1d60) has: IBFIX, IBVARS3S, x17, x28, the cells (S + 108) = length, (FA + 264) = &extra's shadow address (stored by lx_entry, + 0x1b30; the distance half reads it), (FA + 272) = &length's shadow address (MATCH's copy loop reads it), (FA + 376) = left; the change set names frame 264 (the ASan text: frame 344, and the registers s10 = in(), s8 = &distbits, s3 = &extra, s4, which the both code does not keep); NO conjunct on x18 (s2 is the bit count only on the NEEDBITS way); (3) a dry input: b3's ONE stub through IbIn6aW.ib_in_null_at with the adapter lx_ret_null_at (the ASan text walked its own leave, lx_null_leave: the both return leg reloads nothing but a7 and t3). Other comments are the ASan text's and may name ASan numbers. *)
(* ZIB_A, arm group LEN (g-residue,           ): a length symbol's extra bits over the walk's relation on the dsl ASan
   image (the twin of                 's ds_lx): from the symbol's end ls_E through extra = op & 15
   (IbA_LenExt1a.lx_entry), NEEDBITS(extra) (IbA_LenExt2a.lx_loop) and length += BITS(extra) (IbA_LenExt1a.lx_add), to
   the distance code dist_S; or a dry input at in(), which answers 0 (in() has nothing left) and goes on to
   inf_leave. The model is back_extra_am addL (J6BP/IbA_Dist0p, P's model lemmas). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym0p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_Dist0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IbA_LenSym5p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6aW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbWin6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFscr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistPre. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenExt1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenExt1b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenExt2a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R q |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R' ?r] => rewrite (H r) by reflexivity
  end.
Local Ltac fsl Hfr :=
  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.ib_fslot _ _); [exact Hfr | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
Local Ltac mfc :=
  split; [intros ? ?; repeat apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.wbytes_inside; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes;
  first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
(* agree_out across a store inside the franges *)
Local Ltac agw :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes; [| lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
                          | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; intros ? ?; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia].

(* extra = op & 15 in the state *)
Definition lxw (op : Z) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_extra (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) (Z.land op 15)).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Lx.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v). Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v).
  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.

  (* at the distance code dist_S (b2, both image) *)
  Definition lxA_post (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (w2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b w2) I0 M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto6a.IBVARS3S w2 R1
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(S + 108, 4); (S + 116, 4); (FA + 264, 8); (NF + 32, 8)] M M1
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (S + 108) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w2))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 264) 8 ((S + 116) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 272) 8 ((S + 108) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))
    /\ 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w2) <= 258
    /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) < 64
    /\ (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w2)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) + j) < 256).

  (** b2, both image: the extra bits' in() return leg, in the form b3's IbIn6aW.ib_in_null_at asks *)
  Lemma lx_ret_null_at : forall (M0 : word -> option byte) (R0 : bvmap 5 word), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M0 (FA + 472) 8 (NF + 32) ->
    exists R0', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenExt1b.lx_R) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.pcb_innull) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)
                /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [17; 24; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 q).
  Proof using C FP.
    intros M0 R0 G10 G9 C472.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    destruct (lx_ret_null RNG M0 R0 FA NF G10 G9 ltac:(lia) ltac:(lia) C472 (fp_frame472 v RNG FP C))
      as (R' & MS & Q17 & _ & FR).
    exists R'. split; [exact MS|]. split; [exact Q17 | exact FR].
  Qed.

  Lemma ds_lxA : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (op : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto6a.IBVARS3S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw op ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 108) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 272) 8 ((S + 108) / 2 ^ 3 + 2147450880) ->
    16 <= op <= 21 -> Z.land op 32 = 0 -> Z.land op 64 = 0 ->
    3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + 2 ^ (op - 16) - 1 <= 258 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 64 ->
    (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
               0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + j) < 256) ->
    snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b)) = [] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b)) < 2 ^ 31 ->
    (exists w2 R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_extra_am OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_Dist0p.addL (lxw op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt w2
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.ls_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.dist_S) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
       /\ lxA_post b I0 w2 M R1 M1)
    \/ (exists w2 R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_extra_am OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_Dist0p.addL (lxw op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave w2
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.ls_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_leave) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.lxA_leave_post v b w2 M R1 M1).
  Proof using C FP.
    intros b I0 R M op HM HF HV G11 G17 G28 Clen C376 C272 Hop H32 H64 Hl3 Hl258 Hh Hb Hin Hn Hz.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_d_fN v C) as DfN.
    unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (AmF : amem_rng FA 504) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 504 <= S)
      by (assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA)))
            by (intros x Hx; pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H; lia);
          pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P); lia).
    assert (DNS : NF + 40 <= S \/ S + 7176 <= NF + 32)
      by (assert (P : forall x, S <= x < S + 7176 -> ~ (NF <= x < NF + 64))
            by (intros x Hx; exact (proj2 (proj2 (bx_d_sS v C x Hx))));
          pose proof (ptw_iv S 7176 NF 64 ltac:(lia) ltac:(lia) P); lia).
    assert (DNF : NF + 40 <= FA \/ FA + 504 <= NF + 32) by lia.
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof HV as (V25 & V21 & V24).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    assert (E15 : Z.land op 15 = op - 16).
    { change 15 with (Z.ones 4). rewrite Z.land_ones by lia.
      replace op with ((op - 16) + 1 * 2 ^ 4) at 1 by (cbn; lia).
      rewrite Z.mod_add by lia. apply Z.mod_small. cbn. lia. }
    rewrite <- E15 in Hl258.
    destruct (lx_entry M R FA S op (ir_bits (w_r (b_w b))) RNG F9 G11 V21 F23
                ltac:(lia) ltac:(lia) ltac:(lia) H32 H64 Hb DSF AmF Am_S ZS
                ltac:(fsl Hfr)
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R1 & MS1 & R1_10 & R1_12 & R1_11 & R1_18 & FR1).
    unfold lx_mem, lx_target in MS1.
    assert (Hwx_e : is_extra (w_s (lxw op (b_w b))) = Z.land op 15) by reflexivity.
    set (ex := Z.land op 15) in *.
    assert (Hex : 0 <= ex <= 5) by lia.
    assert (Px : 1 <= 2 ^ ex) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
    assert (B116 : 0 <= (S + 116) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (B108 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    set (Mx := wbytes (wbytes M (zw (FA + 264)) (Z_to_le_bytes 8 ((S + 116) / 2 ^ 3 + 2147450880))) (zw (S + 116))
                      (Z_to_le_bytes 4 ex)) in *.
    assert (HMx : IBMEM v (bset_w b (lxw op (b_w b))) I0 Mx).
    { subst Mx.
      exact (ibmem_extst v C b (lxw op (b_w b)) I0 _ ex (ibmem_f264 v C b I0 M _ HM) eq_refl eq_refl eq_refl eq_refl
               eq_refl). }
    assert (MFx : ib_mframe v M Mx) by (subst Mx; mfc).
    assert (AOx : agree_out [(S + 108, 4); (S + 116, 4); (FA + 264, 8); (NF + 32, 8)] M Mx)
      by (subst Mx; agw; agw; apply agree_out_refl).
    assert (Clx : cell s6a_segs Mx (S + 108) 4 (is_length (w_s (b_w b)))) by (subst Mx; cthru).
    assert (C100x : cell s6a_segs Mx (S + 116) 4 ex) by (subst Mx; cthru).
    assert (C264x : cell s6a_segs Mx (FA + 264) 8 ((S + 116) / 2 ^ 3 + 2147450880)) by (subst Mx; cthru).
    assert (C272x : cell s6a_segs Mx (FA + 272) 8 ((S + 108) / 2 ^ 3 + 2147450880)) by (subst Mx; cthru).
    assert (C376x : cell s6a_segs Mx (FA + 376) 8 (ir_left (w_r (b_w b)))) by (subst Mx; cthru).
    assert (HF1 : IBFIX v R1) by (unfold IBFIX; keepr; repeat split; assumption).
    assert (HV1 : IBVARS3S (lxw op (b_w b)) R1) by (unfold IBVARS3S; cbn [lxw wset_s w_r]; keepr; exact HV).
    assert (G17' : getr R1 17 = zw (NF + 32)) by (keepr; exact G17).
    assert (G28' : getr R1 28 = zw 2) by (keepr; exact G28).
    assert (HL16 : 0 <= is_length (w_s (b_w b)) < 2 ^ 16) by lia.
    destruct (Z.eq_dec ex 0) as [X0|XN].
    - (* extra = 0: on to the distance code *)
      left. rewrite (proj2 (Z.eqb_eq ex 0) X0) in MS1. cbv iota in MS1.
      exists (lxw op (b_w b)), R1, Mx.
      split; [apply bx_zero; rewrite Hwx_e; exact X0|]. split; [exact MS1|].
      unfold lxA_post.
      split; [exact MFx|]. split; [exact HMx|]. split; [exact HF1|]. split; [exact HV1|].
      split; [exact G17'|]. split; [exact G28'|].
      split; [exact AOx|]. split; [exact Clx|]. split; [exact C264x|]. split; [exact C272x|]. split; [exact C376x|].
      do 10 (split; [reflexivity|]).
      split; [cbn [lxw wset_s w_s iset_extra is_length]; rewrite X0 in Hl258; cbn in Hl258; lia|].
      split; [exact Hh|]. split; [exact Hb | exact Hin].
    - rewrite (proj2 (Z.eqb_neq ex 0) XN) in MS1. cbv iota in MS1.
      pose proof (bm_fr _ _ _ _ HMx) as Hfrx.
      pose proof (bm_sh _ _ _ _ HMx) as (_ & _ & ZSx & _).
      assert (W92x : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> Mx x <> None)
        by (intros x Hx; apply (bm_map_S _ _ _ _ HMx); lia).
      destruct (Z_le_gt_dec ex (ir_bits (w_r (b_w b)))) as [XB|XL].
      + (* enough bits: the add *)
        left. rewrite (proj2 (Z.leb_le ex (ir_bits (w_r (b_w b)))) XB) in MS1. cbv iota in MS1.
        assert (H64h : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64)
          by (assert (2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
        destruct (lx_add Mx R1 FA S ex (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (is_length (w_s (b_w b))) RNG
                    ltac:(keepr; exact F9) R1_11 ltac:(keepr; exact V25) ltac:(keepr; exact V21)
                    ltac:(lia) ltac:(lia) ltac:(lia) H64h ltac:(lia) HL16 DSF AmF Am_S ZSx C272x ltac:(fsl Hfrx) Clx W92x
                    (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
          as (R2 & MS2 & R2_25 & R2_21 & FR2).
        assert (NB : NEEDBITS ex (lxw op (b_w b)) = ARun tt (lxw op (b_w b))) by (apply needbits_k_done; exact XB).
        pose proof (BITSv_bound (ir_hold (w_r (b_w b))) ex ltac:(lia)) as Bi.
        exists (bx_post addL ex (lxw op (b_w b))), R2,
          (wbytes Mx (zw (S + 108)) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) + BITSv (ir_hold (w_r (b_w b))) ex))).
        split; [rewrite (bx_run addL (lxw op (b_w b)) (lxw op (b_w b)) ltac:(rewrite Hwx_e; lia)
                           ltac:(rewrite Hwx_e; exact NB)); rewrite Hwx_e; reflexivity|].
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        unfold lxA_post.
        split; [apply (ib_mframe_trans v M Mx); [exact MFx|]; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes;
                cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; [lia | lia | intros ? ?; lia]|].
        split; [exact (ibmem_lenst v C (bset_w b (lxw op (b_w b))) (bx_post addL ex (lxw op (b_w b))) I0 Mx
                 (is_length (w_s (b_w b)) + BITSv (ir_hold (w_r (b_w b))) ex) HMx eq_refl eq_refl eq_refl eq_refl
                 eq_refl)|].
        split; [unfold IBFIX; keepr; repeat split; assumption|].
        split.
        { unfold IBVARS3S. cbn [bx_post lsym_drop lxw wset_r wset_s w_r irset_bits irset_hold
            ir_hold ir_bits ir_have].
          rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
          split; [exact R2_25|]. split; [exact R2_21|]. keepr. exact V24. }
        split; [keepr; exact G17|]. split; [keepr; exact G28|].
        split; [agw; exact AOx|].
        split; [apply cell_write_same; lia|].
        split; [apply cell_write_other; [exact C264x | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [apply cell_write_other; [exact C272x | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [apply cell_write_other; [exact C376x | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        do 10 (split; [reflexivity|]).
        split; [cbn [bx_post lsym_drop addL lxw wset_r wset_s w_s w_r iset_extra iset_length is_length]; lia|].
        cbn [bx_post lsym_drop lxw wset_r wset_s w_r w_c irset_bits irset_hold ir_hold ir_bits ir_have ir_next].
        rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym5p.drop_lt _ _ _ Hh (conj (proj1 Hex) XB))|]. split; [lia | exact Hin].
      + (* bits < extra: the loop *)
        rewrite (proj2 (Z.leb_gt ex (ir_bits (w_r (b_w b)))) ltac:(lia)) in MS1. cbv iota in MS1.
        pose proof (lx_loop v C RNG FP 8 (bset_w b (lxw op (b_w b))) I0 R1 Mx ex HMx HF1 HV1 G17' G28'
                      (R1_18 ltac:(lia) ltac:(lia)) C264x C100x
                      ltac:(lia) ltac:(cbn [b_w bset_w lxw wset_s w_r]; lia) Hh Hin
                      ltac:(cbn [b_w bset_w lxw wset_s w_r Z.of_nat Pos.of_succ_nat Pos.succ]; lia)) as L.
        change (b_w (bset_w b (lxw op (b_w b)))) with (lxw op (b_w b)) in L.
        destruct (NEEDBITS_k 8 ex (lxw op (b_w b))) as [[] w1 | w1 | rc w1] eqn:NB; [| | contradiction].
        2:{ (* in() at the loop *)
          right. destruct L as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & FR2 & Hz2 & El2 & Q10 & Q11 & Q1).
          assert (C376' : cell s6a_segs M2 (FA + 376) 8 (ir_left (w_r w1))).
          { rewrite El2.
            eapply cell_agree_out; [exact AO2 | intros ? ? ?; cbn [in_franges] in *; lia | lia | lia | exact C376x]. }
          assert (HF2 : IBFIX v R2) by (unfold IBFIX; rewrite !FR2 by reflexivity; exact HF1).
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.ib_in_null_at v C RNG FP lx_R b w1 I0 R2 M2 lx_R_ret
                      lx_ret_null_at HM2 HF2 Hz2 C376' Q10 Q11 Q1 Hn Hz)
            as (R3 & M3 & MS3 & MF3 & P3).
          exists w1, R3, M3.
          split; [apply bx_leave; [rewrite Hwx_e; lia | rewrite Hwx_e; exact NB]|].
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
          unfold lxA_leave_post.
          split; [exact (ib_mframe_trans v _ _ _ MFx (ib_mframe_trans v _ _ _ MF2 MF3)) | exact P3]. }
        left.
        destruct L as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & HV2 & Q11 & FR2 & Es & Ec & Ep & El & Hh2 & Hb2 & Hin2).
        pose proof HV2 as (W25 & W21 & W24).
        pose proof (bm_fr _ _ _ _ HM2) as Hfr2. pose proof (bm_sh _ _ _ _ HM2) as (_ & _ & ZS2 & _).
        assert (H64h : 0 <= ir_hold (w_r w1) < 2 ^ 64)
          by (assert (2 ^ ir_bits (w_r w1) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
        assert (AOc : forall a n vv, cell s6a_segs Mx a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                      (a + Z.of_nat n <= NF + 32 \/ NF + 40 <= a) -> cell s6a_segs M2 a n vv)
          by (intros a n vv Hc H1 H2 H3; eapply cell_agree_out;
              [exact AO2 | intros ? ? ?; cbn [in_franges] in *; lia | lia | lia | exact Hc]).
        assert (Cl2 : cell s6a_segs M2 (S + 108) 4 (is_length (w_s (b_w b)))) by (apply AOc; [exact Clx | lia | zl | lia]).
        assert (C272_2 : cell s6a_segs M2 (FA + 272) 8 ((S + 108) / 2 ^ 3 + 2147450880))
          by (apply AOc; [exact C272x | lia | zl | zl]).
        destruct (lx_add M2 R2 FA S ex (ir_hold (w_r w1)) (ir_bits (w_r w1)) (is_length (w_s (b_w b))) RNG
                    ltac:(keepr; exact F9) Q11 W25 W21 ltac:(lia) ltac:(lia) ltac:(lia) H64h
                    ltac:(lia) HL16 DSF AmF Am_S ZS2 C272_2 ltac:(fsl Hfr2) Cl2
                    ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM2); lia)
                    (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
          as (R3 & MS3 & R3_25 & R3_21 & FR3).
        pose proof (BITSv_bound (ir_hold (w_r w1)) ex ltac:(lia)) as Bi.
        assert (Ew1s : w_s w1 = w_s (lxw op (b_w b))) by exact Es.
        exists (bx_post addL ex w1), R3,
          (wbytes M2 (zw (S + 108)) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) + BITSv (ir_hold (w_r w1)) ex))).
        split; [rewrite (bx_run addL (lxw op (b_w b)) w1 ltac:(rewrite Hwx_e; lia)
                           ltac:(rewrite Hwx_e; exact NB)); rewrite Hwx_e; reflexivity|].
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
        unfold lxA_post.
        split; [apply (ib_mframe_trans v M Mx); [exact MFx|]; apply (ib_mframe_trans v Mx M2); [exact MF2|];
                apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                [lia | lia | intros ? ?; lia]|].
        split.
        { apply (ibmem_lenst v C (bset_w b w1) _ I0 M2 _ HM2); [| reflexivity .. ].
          cbn [bx_post lsym_drop addL wset_r wset_s w_s b_w bset_w]. rewrite Ew1s. reflexivity. }
        split; [unfold IBFIX; keepr; repeat split; assumption|].
        split.
        { unfold IBVARS3S. cbn [bx_post lsym_drop wset_r wset_s w_r irset_bits irset_hold
            ir_hold ir_bits ir_have].
          rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
          split; [exact R3_25|]. split; [exact R3_21|]. keepr. exact W24. }
        split; [keepr; exact G17|]. split; [keepr; exact G28|].
        split; [agw; intros y Hy; cbn [in_franges] in Hy; rewrite (AO2 y ltac:(cbn [in_franges]; lia));
                apply AOx; cbn [in_franges]; lia|].
        cbn [bx_post lsym_drop addL wset_r wset_s w_s w_c w_r irset_bits irset_hold ir_put ir_left
             iset_length is_length is_mode is_wsize is_whave is_window is_distcode is_distbits is_codes].
        rewrite Ew1s. cbn [lxw wset_s w_s iset_extra is_length is_mode is_wsize is_whave is_window is_distcode
                           is_distbits is_codes].
        split; [apply cell_write_same; lia|].
        split; [apply cell_write_other; [apply AOc; [exact C264x | lia | zl | zl] | ..];
                rewrite ?length_Z_to_le_bytes; lia|].
        split; [apply cell_write_other; [exact C272_2 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [rewrite El; apply cell_write_other; [apply AOc; [exact C376x | lia | zl | zl] | ..];
                rewrite ?length_Z_to_le_bytes; lia|].
        split; [exact Ec|]. split; [exact Ep|]. split; [exact El|].
        do 7 (split; [reflexivity|]).
        split; [lia|].
        cbn [ir_hold ir_bits ir_have ir_next irset_bits irset_hold].
        rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym5p.drop_lt _ _ _ Hh2 (conj (proj1 Hex) (proj1 Hb2)))|]. split; [lia | exact Hin2].
  Qed.
End Lx.
End FXG.
