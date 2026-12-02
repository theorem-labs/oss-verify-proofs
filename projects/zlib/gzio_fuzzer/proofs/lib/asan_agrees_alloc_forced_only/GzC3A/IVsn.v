(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/cjson/cjson_read_fuzzer/proofs/lib/A/F_vsnprintf.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 131 of its 155 lines of code are new or changed and 2116 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzC3A/IVsn.v of this fuzz target, with its module paths changed. *)
(* gzvprintf's vsnprintf call on gzio's ASan image, keeping the text.

   gzvprintf calls vsnprintf through the trampoline 0x470e0 into the sanitizer's vsnprintf interceptor:
   printf_common on the format, REAL vsnprintf (musl, 0xbcaa8), whose vfprintf call is again intercepted (the
   trampoline 0x470dc: printf_common, REAL vfprintf 0xb997c), then the interceptor's write-range check of the
   destination.  libiec61850 the source proves each piece on the same code (GzFPA); this file puts them together
   for any format whose two printf_common walks are silent (GzC3A.IWalk.pcom_ok):
   - ivfsn_snc: the text-keeping ivfsn_stmt (GzFPA.A.F_vsnprintf, as its patch (a) states it) from the vfprintf
     interceptor's walk (IWalk.ivfsn_walkA_g), REAL vfprintf (F_vfprintf.vfprintf_sn_proof) and the interceptor's
     epilogue (I_vfsnw.ivfsn_walkB).
   - ivsnprintf_c: the whole call, from the trampoline to the return: IWalk.ivsn_walkA_g, REAL vsnprintf
     (F_vsnprintf.vsnprintf_proof at ivfsn_snc) and the write-range check and epilogue (I_vsnw2.ivsn_walkC). *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import SysStep ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import FX_lib F_memset F_memcpy F_fwritex F_pop_arg F_printf_iface F_printf_core.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import F_printf_snsink F_sn_write F_towrite F_vfprintf F_vsnprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import F_pkit R_m2s I_consts I_qck F_achk F_fpA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import I_pck I_pcbits I_pchead I_pcfmt I_vprintfw I_vfsnw I_vsnw2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzC3A Require Import IWalk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Spec Require Import PrintfModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** the vfprintf interceptor's printf_common, for every stack pointer REAL vsnprintf can call it at *)
Definition PCSNC (fmt : list Z) (args : list parg) (slots : list word) (A VA lo : Z) (m : mem) : Prop :=
  pfcells m /\ 0 <= VA < 2^63 /\
  forall usp, lo <= usp - IVFW_DEPTH -> usp <= 2^47 -> usp mod 16 = 0 -> usp <= VA ->
    pcom_ok lo A VA (usp + -48) [(usp - IVFW_DEPTH, usp)] m.

(* args_ok at a lower stack pointer: a string outside [lo, sp) is outside [lo, sp') *)
Lemma args_ok_sp_le : forall F0 B0 BS0 m lo sp sp' ap ws args,
  args_ok F0 B0 BS0 m lo sp ap ws args -> sp' <= sp -> args_ok F0 B0 BS0 m lo sp' ap ws args.
Proof.
  intros F0 B0 BS0 m lo sp sp' ap ws args. revert ws. induction args as [|a args IH]; intros ws H Hsp; [destruct ws; exact I|].
  cbn [args_ok] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [Ha Hr].
  split; [| apply IH; assumption].
  destruct a as [s| |i|u|u|d|v]; cbn in Ha |- *; try exact Ha.
  destruct Ha as (slack & BY & HF & PAD & NZ & D1 & D2 & D3 & D4 & CK). exists slack.
  repeat (split; [first [assumption | lia]|]). exact CK.
Qed.

Section WithRIP.
Hypothesis RIP : rip_stmt.

Local Ltac tr_chk C MU := apply (chkr_munch _ _ _ _ _ C MU); intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *; lia.

Theorem ivfsn_snc : ivfsn_stmt PCSNC.
Proof using RIP.
  unfold ivfsn_stmt. intros until o. cbv zeta.
  intros -> -> -> FH FR CKC DST BY HF P1 VAA AOK MODEL FPF ROOM Hn Hbufp ST LO GLO Q47 Q16 SSP MI FRM HA0 HA QF FVA VAHI QCK CKF CKHI
    DD1 DD2 DD3 GD HSH IC STKC FMTC ROD CHD DSH RODF FRX PC.
  destruct PC as (PFC & VAR & PCS).
  set (q := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
  pose proof (PCS q) as PCQ.
  unfold IVF_DEPTH, GLOBALS_TOP, STATIC_SPLIT, kHighShadowEnd in *.
  pose proof (rw_cells_bound _ _ _ _ FH) as FB. cbn [cells_size snfile_head gfile_cells csize Nat.add] in FB.
  pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (Zle_0_nat (length fmt)) as LF0. unfold zlength in HA.
  pose proof HA as HA'. unfold fmt_ok in HA'.
  assert (ESP : sp = Z_to_bv 64 q) by (symmetry; apply Z_to_bv_bv_unsigned).
  (* the interceptor's frame, printf_common, up to REAL vfprintf *)
  eapply evt_cut.
  { rewrite ESP. eapply (ivfsn_walkA_g RIP q Fp A VA lo);
      first [exact ST | exact PFC | exact MI | exact Q16 | (apply PCQ; lia) | lia | (unfold kHighShadowEnd; lia)]. }
  cbv beta. intros ms1 P. unfold ivfA_post in P.
  destruct P as (m1 & t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & MU1 & WM1 & MI1 & ST1 & FRf).
  assert (EU48 : bv_unsigned (Z_to_bv 64 (q + -48)) = q + -48) by (apply unsigned_lit; lia).
  (* REAL vfprintf at q - 48 *)
  assert (AOK1 : args_ok Fp (q + -48 - 352) 80 m1 lo (q + -48) (q + -48 - VF_FRAME) slots args).
  { replace (q + -48 - 352) with (q - 400) by lia. replace (q + -48 - VF_FRAME) with (q - 416) by (unfold VF_FRAME; lia).
    eapply args_ok_vf; [exact AOK | lia | | unfold kHighShadowEnd; lia | unfold SHADOW_HI; lia].
    eapply munch_weaken; [| exact MU1]. unfold sub_fp; intros ?x ?Hx; cbn [outside] in *; lia. }
  assert (STK1 : forall p n, lo <= p -> p + n <= q + -48 -> chkr m1 p n).
  { intros p n' Hp1 Hp2. apply (chkr_munch _ m m1 p n' (STKC p n' Hp1 ltac:(lia)) MU1).
    intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI in *; lia. }
  assert (IC1 : ictx m1) by (apply (ictx_munch _ m m1 IC MU1 WM1); intros ?x ?Hx; cbn [in_rl ICR outside] in *; lia).
  assert (FMTC1 : chkr m1 A (zlength fmt)) by tr_chk FMTC MU1.
  assert (ROD1 : rod_chk m1).
  { destruct ROD as (R1 & R2 & R3). split; [| split]; [tr_chk R1 MU1 | tr_chk R2 MU1 | tr_chk R3 MU1]. }
  assert (RODF1 : rod_chk_fp m1).
  { destruct RODF as (R1 & R2 & R3 & R4 & R5 & R6).
    split; [tr_chk R1 MU1|]. split; [tr_chk R2 MU1|]. split; [tr_chk R3 MU1|]. split; [tr_chk R4 MU1|]. split; [tr_chk R5 MU1 | tr_chk R6 MU1]. }
  assert (FRX1 : frx_cell m1).
  { unfold frx_cell in *. apply (ro_cells_transport asegs _ m m1 _ _ FRX MU1). cbn [disjoint_from cells_size csize Nat.add]. lia. }
  assert (CHD1 : chkr m1 D (zlength o)) by tr_chk CHD MU1.
  destruct SSP as (SSP1 & SSP2). unfold got_ssp, ssp_guard in SSP1, SSP2. unfold va_area in VAA.
  assert (LZB : length (zb fmt) = length fmt) by (unfold zb; apply length_map).
  pose proof (u64s_length slots) as LU. unfold zlength in *.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => transport_after_call asegs m mm MU1 WM1 end.
  clear PCS PCQ PFC STKC IC FMTC ROD RODF FRX CHD AOK.
  eapply evt_cut.
  { eapply (vfprintf_sn_proof RIP) with (Fp := Fp) (CK := CK) (D := D) (n := n) (bufp := bufp) (A := A) (VA := VA) (dn := dn) (junkd := junkd)
      (fmt := fmt) (slots := slots) (args := args) (lo := lo) (canary := canary) (r := r) (o := o);
      rewrite ?EU48; unfold VF_FRAME, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, kHighShadowEnd, zlength.
    all: first [ reflexivity | exact FH | exact FR | exact CKC | exact DST | exact BY | exact HF | exact P1 | exact VAA | exact AOK1
               | exact MODEL | (intros ?B ?TOP ?fl0 ?j1 ?j2 ?lbfw ?frest ?me ?R0 ?F0; exact (FPF Fp _ _ _ _ _ _ _ _ R0 F0)) | exact ROOM | exact Hn
               | exact ST1 | split; [exact SSP1 | exact SSP2] | exact MI1 | exact FRM | exact IC1
               | exact STK1 | exact FMTC1 | exact ROD1 | exact RODF1 | exact FRX1 | exact CHD1 | exact DSH | exact HA | lia ]. }
  cbv beta. intros ms2 P. unfold vfprintf_sn_post in P. rewrite ?EU48 in P.
  destruct P as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & fjunk & m2 & -> & MU2 & WM2 & MI2 & FRM2
                 & FOK & ST2 & SSP' & DST2 & CK2 & FJ2).
  pose proof (rw_cells_transport asegs _ _ _ _ _ FRf MU2 WM2 ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as FRf2.
  replace (ret_pc (Z_to_bv 64 0x4aad8)) with (Z_to_bv 64 0x4aad8) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  (* the interceptor's epilogue *)
  eapply evt_mono.
  { eapply (ivfsn_walkB q VA lo); [exact ST2 | lia | lia | exact FRf2 | exact MI2]. }
  cbv beta. intros ms3 ((v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & ->) & ST3).
  unfold vfprintf_sn_post. rewrite <- ESP.
  exists v0, v1, v2, c1, c2, c3, c4, c5, c6, c7, v3, v4, v5, v6, Ft, fc', fjunk, m2.
  split; [reflexivity|].
  split. { apply (munch_trans _ m m1 m2).
           - eapply munch_weaken; [| exact MU1]. unfold sub_fp; intros ?x ?Hx; cbn [outside] in *; lia.
           - eapply munch_weaken; [| exact MU2]. unfold sub_fp; intros ?x ?Hx; cbn [outside] in *; lia. }
  split; [exact (wmono_trans _ _ _ _ WM1 WM2)|]. split; [exact MI2|]. split; [exact FRM2|]. split; [exact FOK|].
  split; [exact ST3|]. split; [exact SSP'|]. split; [exact DST2|]. split; [exact CK2| exact FJ2].
Qed.
End WithRIP.

(** The whole call.  The interceptor's frame is 2160 bytes; REAL vsnprintf runs below it. *)
Definition IVSN_FRAME : Z := 2160.
Definition IVSN_DEPTH : Z := 8064.   (* IVSN_FRAME + VSN_DEPTH *)

(** printf_common's silence in the vfprintf interceptor, wherever REAL vsnprintf's frame puts the interceptor *)
Definition vf_silent (lo A VA usp D : Z) (dn : nat) (m : mem) : Prop :=
  forall usp' (m' : mem), munch [(lo, usp); (D, D + Z.of_nat dn)] m m' -> wmono asegs m m' ->
    lo <= usp' - IVFW_DEPTH -> usp' <= 2^47 -> usp' mod 16 = 0 -> usp' <= VA ->
    pcom_ok lo A VA (usp' + -48) [(usp' - IVFW_DEPTH, usp')] m'.

(** after the call: r in a0, the callee-saved registers and the floating-point registers but a0 kept, the rounding
    mode 0, and the destination holds the text o, a NUL, then the rest of its old bytes *)
Definition ivsn_c_post (ra : word) (usp : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (D : Z) (dn : nat) (junkd : list byte) (r : Z) (o : list Z) (lo : Z) (canary : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : fcsr0) (m' : mem),
    ms' = MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             Ft (ret_pc ra) fc' None m' (seg_rom asegs)
    /\ munch [(lo, usp); (D, D + Z.of_nat dn)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ frm0 fc'
    /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
    /\ stk asegs m' lo usp
    /\ ssp_cells m' canary
    /\ rw_cells asegs m' D [CB dn (zb o ++ Z_to_bv 8 0 :: skipn (S (length o)) junkd)].

Definition ivsnprintf_c_stmt : Prop :=
  forall (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (usp D n A VA : Z) (dn : nat) (junkd : list byte) (fmt : list Z) (slots : list word) (args : list parg)
         (lo : Z) (canary : word) (r : Z) (o : list Z) (F0 B0 BS0 ap0 : Z),
    rw_cells asegs m D [CB dn junkd] ->
    bytes_at asegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    va_area m VA slots ->
    (forall m', munch [(lo, usp); (D, D + Z.of_nat dn)] m m' -> args_ok F0 B0 BS0 m' lo usp ap0 slots args) ->
    printf_model OUT_sn OUTFP_sn fmt args [] = ITree.Ret (Ok (r, o)) -> r = zlength o ->
    vsn_fp_ok fmt args ->
    (length o < dn)%nat -> (zlength o <= n - 1) -> (1 <= n < 2^31) ->
    stk asegs m lo usp -> (lo <= usp - IVSN_DEPTH) -> (GLOBALS_TOP <= lo) -> (usp <= 2^47) -> (usp mod 16 = 0) ->
    ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
    (65536 <= A) -> fmt_ok A (zlength fmt) VA ->
    (usp <= VA) -> (VA + 8 * zlength slots < 2^63) ->
    (D + Z.of_nat dn <= lo \/ usp <= D) -> (D + Z.of_nat dn <= VA \/ VA + 8 * zlength slots <= D) ->
    (D + Z.of_nat dn <= 65536 \/ GLOBALS_TOP <= D) -> (D + Z.of_nat dn < 2^47) ->
    (D + Z.of_nat dn <= A \/ A + zlength fmt <= D) ->
    (kHighShadowEnd + 8 <= lo) -> ictx m -> (forall p n, lo <= p -> p + n <= usp -> chkr m p n) ->
    chkr m A (zlength fmt) -> rod_chk m -> chkr m D n -> (D + Z.of_nat dn <= SHADOW_LO \/ SHADOW_HI <= D) ->
    rod_chk_fp m -> frx_cell m -> pfcells m -> vsncells m ->
    pcom_ok lo A VA (usp + -IVSN_FRAME) [(usp - IVSNW_DEPTH, usp)] m -> vf_silent lo A VA usp D dn m ->
    evt asegs (ivsn_c_post ra usp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D dn junkd r o lo canary m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A) (Z_to_bv 64 VA)
               a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x471bc) fc None m (seg_rom asegs)).

Section WithRIP2.
Hypothesis RIP : rip_stmt.

Local Ltac tr_chk C MU := apply (chkr_munch _ _ _ _ _ C MU); intros ?x ?Hx; cbn [outside]; unfold SHADOW_LO, SHADOW_HI, kHighShadowEnd in *; lia.

End WithRIP2.
