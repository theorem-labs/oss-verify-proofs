(*                      (                     M3, helper of           (the             via                   ;                        ); api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/D6A/AVfprintfSeA.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                 (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines decided by hand: REVIEW-HEX 0xffffffff is the all-ones 32-bit mask (a value; addr-audit skips all-f literals) (2 lines); REVIEW-GOT AddrAU.a_printf_core_3 is printf_core's prefix-string table in .rodata, not a .got slot, byte-EQUAL on both pins (64 bytes,                      ); word sweep of their d_ words on both ELFs (                    , the 4 M3 texts together): 1 RELOC, 2 BSS, 0 DIFFERENT. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (         ,           ,                 ):                (         ) with the AddrA qualifier wrote no change;
       (          , decimal image literals): line 164 `(65536 <= A)` -> `(AddrAU.img_lo <= A)`; line 168 `inreg rpfx       9` -> `inreg rpfx AddrAU.a_printf_core_3 9`; line 186 `assert (GLO :         <= lo)` -> `assert (GLO : AddrAU.img_hi <= lo)` (by the       names the callee AsanW/F_printf_core and AsanW/StdioFiles use: AddrAU.a_printf_core_3 = CalleeSnp6a.A6A_PFX, GLOBALS_TOP := AddrAU.img_hi; img_lo the same value). Relabel otherwise: the statements are the 11-15 ones with r2 values. *)
(* reloc14 c6b933b538f0a8c01bcb399485bba0f2 *)
(*         (B7 AFPR,           , DEV): musl's vfprintf (AddrAU.f_vfprintf) on stderr over the set-17 dsl ASan image, in the
   footprint form: printf_core's validating pass, the 80-byte internal buffer lent (stderr's buf_size is 0), __towrite,
   printf_core into stderr's sink (AsanW/F_printf_iface.SINK_stderr through the three-region kit, the buffer as the
   third region: D6A/AFwritexSeA), the final f->write(f, 0, 0) = __stdio_write (D6A/AStdioFlushA), the FILE given its
   buffer back with write mode off. The walk is AsanW/F_vfprintf_snA's (the same function) with U's
   DU/Pf/F_fprintf.vfprintf_stderr_proof's FILE steps. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Bytes PropExec Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kitI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_syscalls. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_pop_arg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_pop_argL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_iface3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Strnlen_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Strnlen_proof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_core.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_snfileA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_sn_writeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ATowriteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AStdioFlushA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AFwritexSeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= lia3.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

(** vfprintf's final f->write(f, 0, 0) on the (buffered, program state) sink (U's DU/Pf/Printf_bridge.FLUSH_stderr) *)
Definition FLUSH_stderrA {St : Type} : M (list Z * St) unit :=
  fun bs => let '(buf, st) := bs in
    ebind (stdio_write 2 buf [] st) (fun r => ITree.Ret (Ok (tt, (@nil Z, snd r)))).

(** stderr's FILE as vfprintf leaves it: the buffer given back, wend = wpos = wbase = 0 *)
Definition stderr_wzeroA (m : mem) : Prop :=
  exists (flags mode : word) (tail : list byte),
    rw_cells asegs m RSTDERR (file_cells flags 0 0 0 F_STDIO_WRITE RSTDERR_BUF 0 2 mode 0xffffffff tail)
    /\ Z.land (bv_unsigned flags) 40 = 0.

(** flag facts (U's DU/Pf/F_vfprintf_stdout + F_fprintf, here for the ASan side) *)
Lemma land_sub_maskA : forall u a b, Z.land a b = b -> Z.land u a = 0 -> Z.land u b = 0.
Proof. intros u a b Hab Hu. rewrite <- Hab, Z.land_assoc, Hu. apply Z.land_0_l. Qed.
Lemma mod_128_of_32A : forall a, (a mod 2^32) mod 128 = a mod 128.
Proof.
  intros a. change 128 with (2^7). rewrite <- !Z.land_ones by lia. rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma sx32_mod128A : forall w : word, bv_unsigned (sx32 w) mod 128 = bv_unsigned w mod 128.
Proof.
  intros w. unfold sx32. rewrite unsigned_lit_wrap, swrap32_eq. pose proof (bv_unsigned_in_range 64 w) as R.
  unfold bv_modulus in R. change (2 ^ Z.of_N 64)%Z with 18446744073709551616%Z in R. change (2^64)%Z with 18446744073709551616%Z.
  rewrite <- (mod_128_of_32A (bv_unsigned w)). change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.
Lemma land_low7A : forall a c, 0 <= c < 128 -> Z.land a c = Z.land (a mod 128) c.
Proof. intros a c Hc. change 128 with (2^7). apply land_mod_lowA; lia. Qed.
Lemma flags40_8A : forall f, Z.land f 40 = 0 -> Z.land f 8 = 0.
Proof. intros f. apply land_sub_maskA. reflexivity. Qed.
Lemma flags40_32A : forall f, Z.land f 40 = 0 -> Z.land f 32 = 0.
Proof. intros f. apply land_sub_maskA. reflexivity. Qed.
Lemma sflags_noerr_8A : forall (flags : word), Z.land (bv_unsigned flags) 40 = 0 ->
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 8 = 0.
Proof.
  intros flags H. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 8) with 8.
  rewrite land_low7A, sx32_mod128A, <- land_low7A by lia. apply flags40_8A. exact H.
Qed.
Lemma sflags_noerr_32A : forall (flags : word),
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 32 = 0.
Proof.
  intros flags. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 32) with 0. apply Z.land_0_r.
Qed.
Lemma sflags_olderr0A : forall (flags : word), Z.land (bv_unsigned flags) 40 = 0 -> Z.land (bv_unsigned (sx32 flags)) 32 = 0.
Proof. intros flags H. rewrite land_low7A, sx32_mod128A, <- land_low7A by lia. apply flags40_32A. exact H. Qed.
Lemma sflags_final_40A : forall (flags2 : word), Z.land (bv_unsigned flags2) 32 = 0 -> Z.land (bv_unsigned flags2) 8 = 0 ->
  Z.land (Z.lor (bv_unsigned (sx32 flags2)) 0) 40 = 0.
Proof.
  intros flags2 H32 H8. rewrite Z.lor_0_r. rewrite land_low7A, sx32_mod128A, <- land_low7A by lia.
  replace 40 with (Z.lor 32 8) by reflexivity. rewrite Z.land_lor_distr_r, H32, H8. reflexivity.
Qed.

Section CANSEC1. Context {rc : runConstT}.

Lemma rwc_eqSe : forall m A A' cs, rw_cells asegs m A cs -> A = A' -> rw_cells asegs m A' cs.
Proof. intros m A A' cs H <-. exact H. Qed.

(** args_ok3 across vfprintf's own writes below its sp and into stderr's FILE, with a lower sp *)
Lemma arg_ok3_seA : forall Fp B BS D DS RNG m m' lo sp sp' ap w a,
  arg_ok3 Fp B BS D DS RNG m lo sp ap w a -> sp' <= sp -> munch [(lo, sp); (Fp, Fp + 232)] m m' -> wmono asegs m m' ->
  appW [(lo, sp); (Fp, Fp + 232)] -> arg_ok3 Fp B BS D DS RNG m' lo sp' ap w a.
Proof.
  intros Fp B BS D DS RNG m m' lo sp sp' ap w a H Hsp MU WM AW. destruct a as [s|i|u|d|i|u]; cbn in H |- *; try exact H.
  destruct H as (slack & BYs & Hs & PAD & NZ & D1 & D2 & D3 & D4 & D5 & D6 & RGs & r & RC & IR & RR). exists slack.
  split; [|repeat (split; [first [assumption | lia]|])].
  - eapply bytes_at_transport; [exact BYs | exact MU |].
    cbn [disjoint_from]. rewrite length_app, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_printf_core_common.zb_length. cbn [length]. unfold zlength in *. lia.
  - exists r. split; [| split; [exact IR | exact RR]]. eapply rclean_transport; [exact RC | exact MU | exact WM | exact AW].
Qed.
Lemma args_ok3_seA : forall Fp B BS D DS RNG m m' lo sp sp' ap ws args,
  args_ok3 Fp B BS D DS RNG m lo sp ap ws args -> sp' <= sp -> munch [(lo, sp); (Fp, Fp + 232)] m m' -> wmono asegs m m' ->
  appW [(lo, sp); (Fp, Fp + 232)] -> args_ok3 Fp B BS D DS RNG m' lo sp' ap ws args.
Proof.
  intros Fp B BS D DS RNG m m' lo sp sp' ap ws args. revert ws. induction args as [|a args IH]; intros ws H Hsp MU WM AW; [destruct ws; exact I|].
  cbn [args_ok3] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2].
  split; [eapply arg_ok3_seA; eassumption | apply IH; assumption].
Qed.

Section VFSE.
  Context {St : Type}.

  (** POST: back at ra; the memory changed only in the stack window and stderr's FILE; the FILE given its buffer back
      with write mode off; the sink's buffer empty *)
  Definition vfprintf_seA_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : mem) : unit -> list Z * St -> machine_state -> Prop :=
    fun _ bs ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom asegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ stderr_wzeroA m'
      /\ ssp_cells m' canary
      /\ fst bs = [].

  (** PRE: a0 = stderr, a1 = fmt, a2 = ap; stderr's FILE in either state; the format: static bytes, every conversion
      modelled, no floating one; the arguments: va cells at VA with args_ok3 for the stderr sink (the buffer at
      sp - 352, twice); the clean regions (the stack from lo up to sp, the format, musl's prefix string) and the
      footprint *)
  Definition vfprintf_seA_stmt : Prop :=
    forall RNG (rstk rfmt rpfx : region)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (A VA : Z) (fmt : list Z) (slots : list word) (args : list parg) (lo : Z) (canary : word)
           (flags mode : word) (e wend : Z) (tail : list byte),
      a0 = Z_to_bv 64 RSTDERR -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
      rw_cells asegs m RSTDERR (file_cells flags wend e e F_STDIO_WRITE RSTDERR_BUF 0 2 mode 0xffffffff tail) ->
      Z.land (bv_unsigned flags) 40 = 0 ->
      bytes_at asegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      va_area m VA slots ->
      args_ok3 RSTDERR (bv_unsigned sp - 352) 80 (bv_unsigned sp - 352) 80 RNG m lo (bv_unsigned sp)
        (bv_unsigned sp - VF_FRAME) slots args ->
      fp_calls (length fmt) fmt args = [] ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - VF_DEPTH) -> (KHIGH <= lo) -> (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
      (AddrAU.img_lo <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
      (bv_unsigned sp <= VA) -> (VA + 8 * zlength slots <= 2^47) ->
      ashenv m ->
      rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk ->
      rclean m rfmt -> inreg rfmt A (zlength fmt) -> rclean m rpfx -> inreg rpfx AddrAU.a_printf_core_3 9 ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG VA (8 * zlength slots) ->
      rrng RNG rstk -> rrng RNG rfmt -> rrng RNG rpfx ->
      implAM RNG (mbind (printf_model OUT_stderr OUTFP_stderr fmt args) (fun _ => FLUSH_stderrA)) ([], st)
        (vfprintf_seA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 VFPRINTF) fc None m (seg_rom asegs)).

  Theorem vfprintf_seA_proof : vfprintf_seA_stmt.
  Proof.
    unfold vfprintf_seA_stmt. intros until tail.
    intros -> -> -> FC FL40 BY HF P1 VAA AOK FPC ST LO KH SPHI SSP MI FRM HA0 HA QVA VAHI
      ENV RCS RSlo RShi RCF RFM RCP RPF RGstk RGimg RGva RRS RRF RRP.
    unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, VFPRINTF in *.
    assert (AW : appW [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z).
    { apply appW_cons; [right; exact KH|]. apply appW_cons; [left; cbn; unfold KLOW; lia| apply appW_nil]. }
    assert (AS : ashsafe [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z).
    { apply ashsafe_cons_high; [unfold KHIGH in KH; lia|]. apply ashsafe_cons_file; [lia| lia| apply ashsafe_nil]. }
    assert (GLO : AddrAU.img_hi <= lo) by (unfold KHIGH in KH; lia).
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_printf_core_common.zb_length fmt) as LZB. rewrite LZB in AB.
    pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    assert (RGfmt : rng RNG A (Z.of_nat (length fmt))) by (eapply rng_sub'; [exact RGimg | lia]).
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU1.
    unfold file_cells in FC.
    apply implAM_from_evt.
    (* the 368-byte frame in the pieces the prologue touches *)
    carve_frame 104%nat ST. rename FR into FRhi.
    destruct (stk_split asegs _ lo (bv_unsigned sp + -352) (bv_unsigned sp + -104) ST ltac:(lia)) as [ST' STP]. clear ST. rename ST' into ST.
    carve_frame 16%nat ST. rename FR into FRlo.
    do 12 zs. do 14 zs.
    lazymatch type of STP with stk _ ?mm _ _ =>
      destruct (stk_carve asegs mm (bv_unsigned sp + -352) (bv_unsigned sp + -104) 248 STP ltac:(lia)) as [_ [jB FRb]] end.
    replace (bv_unsigned sp + -104 - Z.of_nat 248)%Z with (bv_unsigned sp + -352)%Z in FRb by lia.
    lazymatch type of FRlo with rw_cells _ ?mm _ ?cl => lazymatch type of FRhi with rw_cells _ _ _ ?ch =>
      assert (FR : rw_cells asegs mm (bv_unsigned sp + -368) (cl ++ ([CB 248 jB] ++ ch)))
        by (apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact FRlo|]; cbn [cells_size csize Nat.add];
            replace (bv_unsigned sp + -368 + Z.of_nat 16)%Z with (bv_unsigned sp + -352)%Z by lia;
            apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact FRb|]; cbn [cells_size csize Nat.add];
            replace (bv_unsigned sp + -352 + Z.of_nat 248)%Z with (bv_unsigned sp + -104)%Z by lia; exact FRhi) end end.
    cbn [app] in FR. clear FRlo FRb FRhi.
    (* pass 1 *)
    pose proof printf_core1_proof3 as PC1. unfold printf_core1_stmt3 in PC1.
    pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV1.
    pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS1. pose proof (rclean_transport _ _ _ _ RCF MU WM AW) as RCF1.
    eapply evtF_cut.
    { eapply (PC1 RNG rstk rfmt); rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength.
      all: first [ exact BY | exact HF | exact P1 | reflexivity | exact ST | exact KH | exact ENV1 | exact RCS1 | exact RCF1
                 | exact RFM | exact RSlo | exact RGimg | exact RGfmt | exact RRS | exact RRF
                 | (unfold ssp_cells, got_ssp, ssp_guard; split; [exact SSP1 | exact SSP2]) | assumption
                 | (eapply rng_sub'; [exact RGstk | lia]) | lia
                 | match goal with |- ?g => idtac "PC1-OPEN:" g; fail 1 end ]. }
    clear ENV1 RCS1 RCF1.
    cbv beta. intros ms' P. clear PC1. unfold printf_core1_post in P.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MUc & WMc & MIc & STc & SSPc).
    rewrite !unsigned_lit in MUc, STc by lia.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m' MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear SSP1 SSP2. destruct SSPc as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    (* FLOCK (lock < 0: none); olderr; flags &= ~F_ERR; buf_size == 0: lend the internal buffer; __towrite *)
    zs. if_lit. zs. zs. if_lit. zs. zs. zs. zs. zs. zs. if_lit.
    do 10 zs.
    pose proof towrite_proofA as TW. unfold towrite_stmt in TW.
    eapply evtF_cut.
    { eapply TW; clear TW; rewrite ?unsigned_lit by lia.
      all: first [ (unfold file_cells; eassumption)
                 | (rewrite unsigned_lit; [apply sflags_noerr_8A; exact FL40|];
                    pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583);
                    pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3;
                    unfold bv_modulus in R3; change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3; lia)
                 | assumption
                 | (eapply rng_sub'; [exact RGimg | lia])
                 | lia
                 | match goal with |- ?g => idtac "TW-OPEN:" g; fail 1 end ]. }
    cbv beta. intros ms' P. clear TW.
    destruct P as (x5' & x6' & x7' & c1 & c2 & c3 & c4 & c5 & c6 & c7 & x28' & x29' & x30' & x31' & mode' & m'' & -> & MUc & WMc & MIt & FCt).
    rewrite !unsigned_lit in MUc, FCt by lia. clear FC.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m'' MUc WMc; clear MUc WMc; try clear MIc end.
    fix_ret.
    zs. if_lit. do 6 zs.
    set (B := bv_unsigned sp + -352) in *.
    (* the frame: the va_list cell, the lent buffer, the rest *)
    match goal with H : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _ |- _ => rename H into FRv end.
    apply (rw_cells_split_CB asegs _ _ [_; _] 248 _ _ [80; 168]%nat) in FRv; [|reflexivity]. cbn [app mk_CB_cells] in FRv.
    apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FRv. destruct FRv as [APC FRv]. cbn [cells_size csize Nat.add app] in FRv.
    apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FRv. destruct FRv as [AP2 FRv]. cbn [cells_size csize Nat.add app] in FRv.
    apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FRv. destruct FRv as [BUFc FRv]. cbn [cells_size csize Nat.add app] in FRv.
    replace (bv_unsigned sp + -368 + Z.of_nat 8 + Z.of_nat 8)%Z with B in BUFc by (unfold B; lia).
    replace (bv_unsigned sp + -368 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 80)%Z with (bv_unsigned sp + -272)%Z in FRv by lia.
    replace (bv_unsigned sp + -368 + Z.of_nat 8)%Z with (bv_unsigned sp + -360)%Z in AP2 by lia.
    match type of BUFc with rw_cells _ _ _ [CB 80 ?b] => set (jb := b) in BUFc end. clearbody jb.
    match type of FRv with rw_cells _ _ _ (CB 168 ?b :: _) => set (jn := b) in FRv end. clearbody jn.
    pose proof (rw_CB_lengthA _ _ _ _ BUFc) as LJB.
    replace (Z_to_bv 64 VA) with (Z_to_bv 64 (VA + 8 * 0)) in APC by (f_equal; lia).
    assert (FR3 : 0 <= Z.land (bv_unsigned (sx32 flags)) 18446744073709551583 < 2^64).
    { pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
      unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
    assert (SNK : SINK_stderr (St:=St) B m'' ([], st)).
    { unfold SINK_stderr. cbn [fst].
      exists (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583)), mode', tail, jb.
      change (zlength (@nil Z)) with 0. rewrite Z.add_0_r. cbn [zb map app].
      split; [unfold file_cells; exact FCt|]. rewrite unsigned_lit by lia.
      split; [apply sflags_noerr_32A|]. split; [apply sflags_noerr_8A; exact FL40|]. split; [exact BUFc|].
      unfold zlength, GLOBALS_TOP. cbn [length]. rewrite LJB. unfold B. lia. }
    (* pass 2: printf_core on the (buf, st) sink, then the flush *)
    apply evtF_done.
    pose proof (printf_core_proof3 (list Z * St) RSTDERR B 80 B 80 rstk rstk (SINK_stderr B) TOPOK_none OUT_stderr OUTFP_stderr
                  (stderr_sink_frame3A B) (stderr_sink_flagsA B) topok_noneA (fwritex_stderr3_proofA St B rstk)
                  strnlen_a_proof) as PC2.
    unfold printf_core_stmt3 in PC2.
    pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV2.
    pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS2. pose proof (rclean_transport _ _ _ _ RCF MU WM AW) as RCF2.
    pose proof (rclean_transport _ _ _ _ RCP MU WM AW) as RCP2.
    assert (RBI : inreg rstk B 80) by (unfold inreg, B; lia).
    assert (AW1 : appW [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z) by exact AW.
    eapply implAM_bind.
    { eapply PC2 with (i := 0%Z) (slots := slots) (lo := lo) (VA := VA) (canary := canary) (RNG := RNG) (rstk := rstk) (rfmt := rfmt) (rpfx := rpfx);
        clear PC2; rewrite ?unsigned_lit by lia;
        unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, TOPOK_none, zlength.
      all: first [ exact SNK | exact BY | exact HF | reflexivity | exact APC | exact VAA | exact ENV2 | exact RCS2 | exact RCF2
                 | exact RCP2 | exact RFM | exact RPF | exact RBI | exact RSlo | exact KH | exact I
                 | exact RGimg | exact RGva | exact RGfmt | exact RRS | exact RRF | exact RRP
                 | (cbn [skipn Z.to_nat]; replace (bv_unsigned sp + -368)%Z with (bv_unsigned sp - 368)%Z by lia;
                    eapply args_ok3_seA; [exact AOK | lia | exact MU1 | exact WM | exact AW1])
                 | (rewrite FPC; apply Forall_nil)
                 | (match goal with H : stk _ _ ?l ?h |- stk _ _ ?l ?h => exact H end)
                 | (split; [exact SSP1 | exact SSP2]) | exact FRM | assumption
                 | (eapply rng_sub'; [exact RGstk | lia])
                 | (eapply rng_sub'; [exact RGimg | lia])
                 | (right; lia) | (left; lia)
                 | lia
                 | match goal with |- ?g => idtac "PC2-OPEN:" g; fail 1 end ]. }
    cbv beta. intros r' [buf3 st3] ms' P. clear PC2 MU1 VAA AOK ENV2 RCS2 RCF2 RCP2.
    unfold printf_core_post3 in P. rewrite !unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & apv & m3 & -> & MUc & WMc & MI3
                   & FRM' & FOK & ST3 & SNK3 & SSP3 & APC3 & Hr).
    unfold SR3 in MUc. cbn [app] in MUc.
    clear SNK APC BUFc FCt.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m3 MUc WMc; clear MUc WMc end.
    cbv beta. apply implAM_from_evt.
    fix_ret.
    clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    (* ret; olderr & F_ERR; saved_buf != 0: f->write(f, 0, 0) through the FILE's write field = __stdio_write *)
    pose proof SNK3 as SNK3'. destruct SNK3' as (flags2 & mode2 & tail2 & rest2 & FC3 & FL32 & FL8 & BUF3 & LEN3 & BHI3 & BLO3).
    cbn [fst] in FC3, BUF3, LEN3. unfold file_cells in FC3.
    zs. zs. zs. if_lit.
    zs. zs. zs. zs. zs.
    apply evtF_done.
    unfold implAM, FLUSH_stderrA. cbv beta iota zeta.
    eapply ITreeAU2.implF_ebind.
    { apply implAM_unfold.
      eapply (stdio_write_flush_coreA St B RNG) with (lo := lo) (canary := canary); rewrite ?unsigned_lit by lia;
        unfold OUT_DEPTH, GLOBALS_TOP.
      all: first [ exact SNK3 | reflexivity
                 | (match goal with H : stk _ _ ?l ?h |- stk _ _ ?l ?h => exact H end)
                 | (split; [exact SSP1 | exact SSP2]) | assumption
                 | (eapply rng_sub'; [exact RGstk | lia])
                 | (eapply rng_sub'; [exact RGimg | lia])
                 | (right; unfold B; lia)
                 | lia
                 | match goal with |- ?g => idtac "FLUSH-OPEN:" g; fail 1 end ]. }
    intros [[] st4] RNG' ms' (-> & P). cbn [fst snd] in P.
    unfold stdio_write_flush_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (z5 & z6 & z7 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & z28 & z29 & z30 & z31 & m4 & -> & MUc & WMc & MI4 & ST4
                   & SNK4 & SSP4).
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m4 MUc WMc; clear MUc WMc end.
    apply ITreeAU2.implF_ret_ok. cbn [snd]. fix_ret.
    clear SNK3. try clear FC3. try clear BUF3.
    destruct SNK4 as (flags4 & mode4 & tail4 & rest4 & FC4 & FL32' & FL8' & BUF4 & LEN4 & _ & _). cbn [fst snd] in FC4, BUF4, LEN4.
    unfold file_cells in FC4. change (zlength (@nil Z)) with 0 in FC4. rewrite Z.add_0_r in FC4.
    clear SSP1 SSP2. destruct SSP4 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    (* if (!f->wpos) ret = -1; restore the FILE (wpos = wbase = wend = 0, buf = saved_buf, buf_size = 0) *)
    do 9 zs.
    (* if (ferror(f)) ret = -1; f->flags |= olderr; no unlock *)
    zs. zs. zs. zs. zs. zs. zs. zs. if_lit.
    (* canary, epilogue *)
    zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
    do 9 zs.
    (* the frame back in one piece, released *)
    lazymatch goal with A1 : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _, A2 : rw_cells _ ?mm (bv_unsigned sp + -360)%Z _,
                        BU : rw_cells _ ?mm B [CB 80 ?bb], FR : rw_cells _ ?mm (bv_unsigned sp + -272)%Z ?rest |- _ =>
      assert (FALL : rw_cells asegs mm (bv_unsigned sp + -368) ([C8 apv] ++ [C8 (Z_to_bv 64 VA)] ++ [CB 80 bb] ++ rest));
      [ apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact A1|];
        apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eqSe; [exact A2 | lia] |];
        apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eqSe; [exact BU | unfold B; lia] |];
        cbn [cells_size csize Nat.add app]; eapply rwc_eqSe; [exact FR | lia]
      | clear A1 A2 BU FR ] end.
    cbn [app] in FALL.
    lazymatch goal with ST5 : stk _ _ lo (bv_unsigned sp + -368)%Z |- _ => release_frame FALL ST5 (bv_unsigned sp) end.
    apply evtF_done. split; [reflexivity|].
    unfold vfprintf_seA_post. repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [assumption|].
    split.
    { exists (Z_to_bv 64 (Z.lor (bv_unsigned (sx32 flags4)) (Z.land (bv_unsigned (sx32 flags)) 32))), mode4, tail4.
      split; [unfold file_cells; eassumption|].
      rewrite (sflags_olderr0A flags FL40). rewrite unsigned_lit; [apply sflags_final_40A; [exact FL32' | exact FL8']|].
      rewrite Z.lor_0_r. pose proof (bv_unsigned_in_range 64 (sx32 flags4)) as R4. unfold bv_modulus in R4.
      change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R4. lia. }
    split; [split; [exact SSP1 | exact SSP2]|].
    reflexivity.
  Qed.
End VFSE.

End CANSEC1.
