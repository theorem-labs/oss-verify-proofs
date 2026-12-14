(* W5N (                  , the iinit re-point,           s3, part A): inflateReset2 at         at every zlib
   windowBits the harness passes (0 and 9..15; RtLoop.iwbits_of / rt_settings.c inf_window_bits_of), from W5N/P/Z_ireset2's
   walk at 15 (ireset2_spec). NEW file. *)
(* W5N at 1.4 (pc-inflate           , round B inflate class): REWRITTEN for zlib 1.4. inflateReset2 is gone (W5N
   Z_ireset2 now walks 1.4's inflateReset at        , ireset14_spec, at windowBits 15). At 1.4, inflateInit2_ itself
   decodes windowBits (Zn_iinit_wb) and stores wrap = reqwrap = ir2_wrap iwb, reqbits = wbits = ir2_wb iwb before it
   calls inflateReset; with reqbits = wbits, inflateReset takes the same path at every windowBits of the band, except
   at wrap 0 (raw), where its `beq a0, zero` at         skips the adler store (strm->adler keeps the caller's 0).
   ireset14_spec_wb is ireset14_spec at [iwb]: the pre / post cells carry ir2_wrap / ir2_wb, the adler is wrap & 1.
   The names iwb_zl / iwb_w5 / iwb_w5_cases are kept from the 1.3.1 file. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Image asan_agrees.Lib.ZBridge asan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_ireset2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.RefInflateInit_run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the zlib windowBits the harness passes to inflateInit2 *)
Definition iwb_zl (iwb : Z) : Prop := iwb = 0 \/ 9 <= iwb <= 15.

(** [ZG] W5N's band over the widened UWS: zlib 0 / 9..15, gzip 16 / 25..31, auto-detect 32 / 41..47 ([N4b] 16 / 32, the
    gzip header window 0), [N7] raw -15..-9 (wrap 0) *)
Definition iwb_w5 (iwb : Z) : Prop := iwb_zl iwb \/ iwb = 16 \/ 25 <= iwb <= 31 \/ iwb = 32 \/ 41 <= iwb <= 47
                                      \/ -15 <= iwb <= -9.   (* [N7] raw: wrap 0 *)

Lemma iwb_zl_w5 : forall iwb, iwb_zl iwb -> iwb_w5 iwb.
Proof. intros iwb H. left. exact H. Qed.

Lemma iwb_w5_cases : forall iwb, iwb_w5 iwb ->
  ((iwb = 0 \/ iwb = 16 \/ iwb = 32) \/ (iwb = -15 \/ iwb = -14 \/ iwb = -13 \/ iwb = -12 \/ iwb = -11 \/ iwb = -10 \/ iwb = -9))
  \/ iwb = 9 \/ iwb = 10 \/ iwb = 11 \/ iwb = 12 \/ iwb = 13 \/ iwb = 14 \/ iwb = 15
  \/ iwb = 25 \/ iwb = 26 \/ iwb = 27 \/ iwb = 28 \/ iwb = 29 \/ iwb = 30 \/ iwb = 31
  \/ iwb = 41 \/ iwb = 42 \/ iwb = 43 \/ iwb = 44 \/ iwb = 45 \/ iwb = 46 \/ iwb = 47.
Proof. intros iwb H. unfold iwb_w5, iwb_zl in H. lia. Qed.

(** at a concrete windowBits, ir2_wrap / ir2_wb as numerals (lia and the branch tactics read numerals) *)
Ltac ir2_norm :=
  repeat match goal with
  | H : context [ir2_wrap ?n] |- _ =>
      let v := eval vm_compute in (ir2_wrap n) in
      lazymatch v with ir2_wrap _ => fail | _ => change (ir2_wrap n) with v in H end
  | H : context [ir2_wb ?n] |- _ =>
      let v := eval vm_compute in (ir2_wb n) in
      lazymatch v with ir2_wb _ => fail | _ => change (ir2_wb n) with v in H end
  end.

(** the head as inflateInit2_ leaves it at windowBits [iwb] (ireset14_pre at 15): wrap = reqwrap = ir2_wrap iwb,
    reqbits = wbits = ir2_wb iwb *)
Definition ireset14_pre_wb (iwb S : Z) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz (ir2_wrap iwb)); C4 (wz (ir2_wrap iwb)); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz (ir2_wb iwb)); C4 (wz (ir2_wb iwb)); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)].

Lemma ireset14_pre_wb_15 : forall S, ireset14_pre_wb 15 S = ireset14_pre S.
Proof. reflexivity. Qed.

(** after inflateReset at windowBits [iwb] (ireset14_post at 15) *)
Definition ireset14_post_wb (iwb S As : Z) : list cell :=
  [C8 (wz S); C8 (wz 16180); C4 (wz (ir2_wrap iwb)); C4 (wz (ir2_wrap iwb)); C8 (wz (-4294967296)); C4 (wz 32768); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz (ir2_wb iwb)); C4 (wz (ir2_wb iwb)); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz (As + 1384)); C8 (wz (As + 1384));
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz (As + 1384))].

Lemma ireset14_post_wb_15 : forall S As, ireset14_post_wb 15 S As = ireset14_post S As.
Proof. reflexivity. Qed.

(** ireset14_post_st at windowBits [iwb]: the stream's adler is wrap & 1 (at wrap 0 the caller's 0, kept) *)
Definition ireset14_post_st_wb (iwb S As lo : Z) (ni ai no ao : Z) (p1 p2 jdt jrs : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' S (zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); C4 (wz 0); CB 4 jdt;
                                                           C8 (wz (Z.land (ir2_wrap iwb) 1)); CB 8 jrs])
    /\ rw_cells psegs m' As (ireset14_post_wb iwb S As)
    /\ rw_cells psegs m' (As + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); C4 (wz 0)].

Lemma ireset14_spec_wb : forall (iwb S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt0 jdt jad jrs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  iwb_w5 iwb ->
  (ir2_wrap iwb = 0 -> jad = le8 (wz 0)) ->   (* [N7] raw: inflateReset leaves the adler alone; the caller's is 0 *)
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs]) ->
  rw_cells psegs m As (ireset14_pre_wb iwb S) ->
  rw_cells psegs m (As + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)] ->
  bv_unsigned sp <= S -> S + 112 < 2^63 -> 0 < As -> As + 7176 <= lo ->
  mem_inv psegs m ->
  evt psegs (ireset14_post_st_wb iwb S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_INFLATERESET) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros HB HAD STK LO1 LO2 ZS GA GT SPS S63 As0 As1 MI.
  pose proof (iwb_w5_cases iwb HB) as HC. clear HB.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zs_pub in ZS. cbn [app] in ZS. unfold ireset14_pre_wb in GA. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  pose proof (proj1 (proj1 ZS)) as ZWF.
  destruct HC as [[HC0|HCR]|HC].
  - (* windowBits 0 / 16 / 32: wrap 5 / 6 / 7 (nonzero): ireset14_spec's path *)
    destruct HC0 as [-> | [-> | -> ] ]; ir2_norm;
    (unfold Z_INFLATERESET; carve_frame 32%nat STK;
     do 8 zs; br_false; do 2 zs; br_false; do 2 zs; br_false; do 2 zs; br_false; do 2 zs; br_true;
     do 6 zs; br_false; do 3 zs; br_true;
     do 4 zs;
     do 2 zs; br_false; do 2 zs; br_false; do 2 zs; br_false; do 4 zs; br_false;
     do 10 zs; br_false;
     do 3 zs;
     do 11 zs;
     apply (rw_cells_merge psegs _ As [C8 (wz S)] [C4 (wz 16180); C4 (wz 0)]) in GA; cbn [cells_size csize cells_bytes cbytes app Nat.add] in GA;
     zs; do 5 zs; do 5 zs;
     release_frame FR STK (bv_unsigned sp);
     zs;
     apply evt_done; unfold ireset14_post_st_wb; do 15 eexists; split; [reflexivity|];
     split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact STK|];
     split; [unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|]; split; [exact GA| exact GT]).
  - (* [N7] windowBits -15..-9 (raw, wrap 0): the `beq a0, zero` at         is taken to        , past the adler store;
       the adler cell keeps the caller's 0 *)
    assert (EAD : jad = le8 (wz 0)) by (apply HAD; destruct HCR as [-> | [-> | [-> | [-> | [-> | [-> | -> ] ] ] ] ] ]; reflexivity).
    subst jad. clear HAD.
    destruct HCR as [-> | [-> | [-> | [-> | [-> | [-> | -> ] ] ] ] ] ]; ir2_norm;
    (unfold Z_INFLATERESET; carve_frame 32%nat STK;
     do 8 zs; br_false; do 2 zs; br_false; do 2 zs; br_false; do 2 zs; br_false; do 2 zs; br_true;
     do 6 zs; br_false; do 3 zs; br_true;
     do 4 zs;
     do 2 zs; br_false; do 2 zs; br_false; do 2 zs; br_false; do 4 zs; br_false;
     do 10 zs; br_true;
     zs;
     do 11 zs;
     apply (rw_cells_merge psegs _ As [C8 (wz S)] [C4 (wz 16180); C4 (wz 0)]) in GA; cbn [cells_size csize cells_bytes cbytes app Nat.add] in GA;
     zs; do 5 zs; do 5 zs;
     release_frame FR STK (bv_unsigned sp);
     zs;
     apply evt_done; unfold ireset14_post_st_wb; do 15 eexists; split; [reflexivity|];
     split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact STK|];
     split; [unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; eapply rw_cells_recast; [exact ZS| |];
             [cbn [cells_wf cell_wf] in ZWF |- *; tauto| reflexivity]|];
     split; [exact GA| exact GT]).
  - (* windowBits 9..15, 25..31, 41..47: ireset14_spec's path at wrap 5 / 6 / 7 *)
    repeat match goal with H : iwb = _ \/ _ |- _ => destruct H as [-> | H] end; try subst iwb; ir2_norm;
    (unfold Z_INFLATERESET; carve_frame 32%nat STK;
     do 8 zs; br_false; do 2 zs; br_false; do 2 zs; br_false; do 2 zs; br_false; do 2 zs; br_true;
     do 6 zs; br_false; do 3 zs; br_true;
     do 4 zs;
     do 2 zs; br_false; do 2 zs; br_false; do 2 zs; br_false; do 4 zs; br_false;
     do 10 zs; br_false;
     do 3 zs;
     do 11 zs;
     apply (rw_cells_merge psegs _ As [C8 (wz S)] [C4 (wz 16180); C4 (wz 0)]) in GA; cbn [cells_size csize cells_bytes cbytes app Nat.add] in GA;
     zs; do 5 zs; do 5 zs;
     release_frame FR STK (bv_unsigned sp);
     zs;
     apply evt_done; unfold ireset14_post_st_wb; do 15 eexists; split; [reflexivity|];
     split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact STK|];
     split; [unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|]; split; [exact GA| exact GT]).
Qed.
