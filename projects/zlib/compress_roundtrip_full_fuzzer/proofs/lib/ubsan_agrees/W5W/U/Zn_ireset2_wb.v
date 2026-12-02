(* W5W/U/Zn_ireset2_wb.v at zlib 1.4 (                  ,           s3: the Z_iinit family; DEV draft r0). REWRITTEN.
   The 1.3.1 text (d7 stage;        's U twin of plain                    ) walked 1.3.1's inflateReset2 on the
   7160-byte state. At 1.4 (U image ZL2W/RtImageU) inflateInit2_ (       ) zeroes the 7176-byte state, stores strm and
   mode HEAD, and calls inflateReset2 (       ), which decodes windowBits, stores wrap = reqwrap = ir2_wrap iwb and
   reqbits = wbits = ir2_wb iwb, and tail-jumps to inflateReset (       ). (In the plain RT image inflateReset2 is
   inlined into inflateInit2_; plain W5N/P/Zn_ireset2_wb at 1.4 states inflateReset alone. Its pre / post names are
   kept here.) ireset2_spec_wb is W5W/U/Z_ireset2.ireset2_spec at every windowBits of iwb_w5; the walk is one per
   windowBits, with the step scripts of W5W/U/Z_ireset2:
   - zlib / gzip / auto at a window 9..15 (wrap 5 / 6 / 7): ireset2_spec's path;
   - windowBits 0 / 16 / 32 (wbits 0): `bgeu a2, a3` at         is taken to        , whose `beqz a1` goes to        ;
   - raw -15..-9 (wrap 0): `bltz a1` at         is taken to         (s1 := 0, a1 := -a1, then         as at 9..15);
     inflateReset's `beqz a0` at         is taken past the adler store, so the caller's 0 stays.
   The names iwb_zl / iwb_w5 / iwb_zl_w5 / iwb_w5_cases are kept from the 1.3.1 file (M0J/IRepU names them). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ireset2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefInflateInit_run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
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

(** the head as inflateReset2 leaves it at windowBits [iwb] (W5W/U/Z_ireset2.ireset14_pre at 15): wrap = reqwrap =
    ir2_wrap iwb, reqbits = wbits = ir2_wb iwb (plain W5N's name) *)
Definition ireset14_pre_wb (iwb S : Z) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz (ir2_wrap iwb)); C4 (wz (ir2_wrap iwb)); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz (ir2_wb iwb)); C4 (wz (ir2_wb iwb)); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)].

Lemma ireset14_pre_wb_15 : forall S, ireset14_pre_wb 15 S = ireset14_pre S.
Proof. reflexivity. Qed.

(** after inflateReset at windowBits [iwb] (ireset14_post at 15) *)
Definition ireset_post_wb (iwb S As : Z) : list cell :=
  [C8 (wz S); C8 (wz 16180); C4 (wz (ir2_wrap iwb)); C4 (wz (ir2_wrap iwb)); C8 (wz (-4294967296)); C4 (wz 32768); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz (ir2_wb iwb)); C4 (wz (ir2_wb iwb)); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz (As + 1384)); C8 (wz (As + 1384));
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz (As + 1384))].

Lemma ireset_post_wb_15 : forall S As, ireset_post_wb 15 S As = ireset14_post S As.
Proof. reflexivity. Qed.

(** W5W/U/Z_ireset2.ireset2_post at windowBits [iwb]: the stream's adler is wrap & 1 (at wrap 0 the caller's 0, kept);
    the 1.3.1 names ireset_post_wb / ireset2_post_wb are kept for pc-inflate's Zn_iinit_wb (      ) *)
Definition ireset2_post_wb (iwb S As lo : Z) (ni ai no ao : Z) (p1 p2 jdt jrs : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' S (zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); C4 (wz 0); CB 4 jdt;
                                                           C8 (wz (Z.land (ir2_wrap iwb) 1)); CB 8 jrs])
    /\ rw_cells usegs m' As (ireset_post_wb iwb S As)
    /\ rw_cells usegs m' (As + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); C4 (wz 0)].

Lemma ireset2_post_wb_15 : forall S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m ms',
  ireset2_post_wb 15 S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m ms'
  <-> ireset2_post S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m ms'.
Proof. intros. reflexivity. Qed.

Lemma ireset2_spec_wb : forall (iwb S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt0 jdt jad jrs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  iwb_w5 iwb ->
  (ir2_wrap iwb = 0 -> jad = le8 (wz 0)) ->   (* [N7] raw: inflateReset leaves the adler alone; the caller's is 0 *)
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> 0x40000 <= lo ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 4 jdt0; CB 4 jdt; CB 8 jad; CB 8 jrs]) ->
  rw_cells usegs m As (ireset_pre S) ->
  rw_cells usegs m (As + 7160) [C8 (wz 0); C4 (wz 0); C4 (wz 0)] ->
  bv_unsigned sp <= S -> S + 112 < 2^63 -> 0 < As -> As + 7176 <= lo ->
  mem_inv usegs m ->
  S mod 8 = 0 -> As mod 16 = 0 ->   (* [U] UBSan's alignment checks *)
  evt usegs (ireset2_post_wb iwb S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz iwb) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_INFLATERESET2) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HB HAD STK LO1 LO2 ZS GA GT SPS S63 As0 As1 MI SM AM.
  pose proof (iwb_w5_cases iwb HB) as HC. clear HB.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold zs_pub in ZS. cbn [app] in ZS. unfold ireset_pre in GA. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  pose proof (proj1 (proj1 ZS)) as ZWF.
  unfold Z_INFLATERESET2. carve_frame 48%nat STK.
  destruct HC as [[HC0|HCR]|HC].
  - (* windowBits 0 / 16 / 32 (wbits 0; wrap 5 / 6 / 7): `bgeu a2, a3` at         taken to        , `beqz a1` taken
       to         *)
    destruct HC0 as [-> | [-> | -> ] ];
    (ireset2_check S As;
     ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x64)%Z); zs; br_false;
     ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x70)%Z); zs; br_false;
     ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x98)%Z); zs; br_true;
     ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0xfc)%Z); zs; br_true;
     ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0xa0)%Z); zs; br_true;
     ireset2_store;
     ireset14_check S As; ireset14_mid As; br_false; ireset14_fin S As GA;
     release_frame FR STK (bv_unsigned sp);
     zs;
     apply evt_done; unfold ireset2_post_wb; do 15 eexists; split; [reflexivity|];
     split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact STK|];
     split; [unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|]; split; [exact GA| exact GT]).
  - (* [N7] windowBits -15..-9 (raw, wrap 0): `bltz a1` taken to        ; `bltu a1, a2` (a2 = -15) not taken; s1 := 0,
       a1 := -a1 (9..15); then         as at 9..15; inflateReset's `beqz a0` at         taken past the adler store *)
    assert (EAD : jad = le8 (wz 0)) by (apply HAD; destruct HCR as [-> | [-> | [-> | [-> | [-> | [-> | -> ] ] ] ] ] ]; reflexivity).
    subst jad. clear HAD.
    destruct HCR as [-> | [-> | [-> | [-> | [-> | [-> | -> ] ] ] ] ] ];
    (ireset2_check S As;
     ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x64)%Z); zs; br_true;
     ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x84)%Z); zs; br_false;
     ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x98)%Z); zs; br_false;
     ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0xa0)%Z); zs; br_true;
     ireset2_store;
     ireset14_check S As; ireset14_mid As; br_true; ireset14_fin S As GA;
     release_frame FR STK (bv_unsigned sp);
     zs;
     apply evt_done; unfold ireset2_post_wb; do 15 eexists; split; [reflexivity|];
     split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact STK|];
     split; [unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; eapply rw_cells_recast; [exact ZS| |];
             [cbn [cells_wf cell_wf] in ZWF |- *; tauto| reflexivity]|];
     split; [exact GA| exact GT]).
  - (* windowBits 9..15, 25..31, 41..47: ireset2_spec's path at wrap 5 / 6 / 7 *)
    repeat match goal with H : iwb = _ \/ _ |- _ => destruct H as [-> | H] end; try subst iwb;
    (ireset2_check S As;
     ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x64)%Z); zs; br_false;
     ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x70)%Z); zs; br_false;
     ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0x98)%Z); zs; br_false;
     ir14_wk (symaddr (Symbols.Ubsan.s_inflateReset2 + 0xa0)%Z); zs; br_true;
     ireset2_store;
     ireset14_check S As; ireset14_mid As; br_false; ireset14_fin S As GA;
     release_frame FR STK (bv_unsigned sp);
     zs;
     apply evt_done; unfold ireset2_post_wb; do 15 eexists; split; [reflexivity|];
     split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact STK|];
     split; [unfold zs_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|]; split; [exact GA| exact GT]).
Qed.
