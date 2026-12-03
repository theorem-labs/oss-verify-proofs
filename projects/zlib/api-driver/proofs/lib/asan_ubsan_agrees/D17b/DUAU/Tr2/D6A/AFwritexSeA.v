(*                      (                     M3, helper of           (the             via                   ;                        ); api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/D6A/AFwritexSeA.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines decided by hand: REVIEW-HEX 0xffffffff is the all-ones 32-bit mask (a value; addr-audit skips all-f literals); word sweep of their d_ words on both ELFs (                    , the 4 M3 texts together): 1 RELOC, 2 BSS, 0 DIFFERENT.     PROOF-ONLY speed fix (the DUA SLOW row on this text, l.246: intros; tauto. 28.3 s, NEXT split by hand): out3_of_outA's propositional munch_weaken side goal is closed directly (decompose [and]; repeat split; assumption) instead of by tauto (25.8 s u on AU); statements unchanged. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (         ,           ,                 ):                (         ) with the AddrA qualifier; REVIEW line 38 -> (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x100) <= wpos; REVIEW line 38 -> [(AddrAU.d___stderr_FILE + 40, AddrAU.d___stderr_FILE + 48); REVIEW line 45 -> [(AddrAU.d___stderr_FILE + 40, AddrAU.d___stderr_FILE + 48); REVIEW line 158 -> rw_cells asegs m2 (addr! got_ssp) [C8 (Z_to_bv 64 AddrAU.d___stack_chk_guard)]; REVIEW line 160 -> rw_cells asegs m2 AddrAU.d___stack_chk_guard [C8 canary]. Code offsets are kept because             marks the function equal (api-driver.asan vs 17b); data values by the       lemma / definition they meet (Stdio_kit.ashsafe_cons_high, AsanW/F_syscalls got_ssp / ssp_guard). Lib/AddrEval imported for addr! (and D17b.DUA.AddrA required). (Line numbers as in the retarget_r5 report.) Relabel otherwise: the statements are the 11-15 ones with r2 values. *)
(* reloc14 e24246cfdf5087e3214a5b8b11c47d5b *)
(*         (B7 AFPR,           , DEV): AsanW/F_printf_iface.fwritex_stderr_stmt proved on the set-16 dsl ASan image:
   musl's __fwritex (AddrAU.f___fwritex) as printf_core's out() while stderr lends vfprintf's 80-byte internal buffer
   (SINK_stderr B), against OUT_stderr. A chunk that fits is copied into the buffer (AsanW/F_fwritex_gen.fwx_fit_plain,
   through ASan's memcpy interceptor: the chunk's clean region rs and the buffer's, RB); otherwise __fwritex tail-calls
   f->write = __stdio_write (fwx_nofit, then F_stdio_write.stdio_write_spec), which writes the buffered bytes and the
   chunk. The twin of U's                    , in                       's footprint form. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_syscalls. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_stdio_write. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_fwritex_gen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_fwritex_stdout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_iface3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.

(** the memcpy interceptor's window facts for stderr's FILE (its lock word) and a chunk in the lent buffer *)
Lemma ashsafe_stderrA : forall wpos l, (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x100) <= wpos -> ashsafe [(AddrAU.d___stderr_FILE + 40, AddrAU.d___stderr_FILE + 48); (wpos, wpos + l)].
Proof.
  intros wpos l H. apply ashsafe_cons_file; [lia| lia|].
  apply ashsafe_cons_high; [lia| apply ashsafe_nil].
Qed.

Lemma appW_stderrA : forall wpos l, (wpos + l <= KLOW \/ KHIGH <= wpos) ->
  appW [(AddrAU.d___stderr_FILE + 40, AddrAU.d___stderr_FILE + 48); (wpos, wpos + l)].
Proof.
  intros wpos l H. apply appW_cons; [left; cbn; unfold KLOW; lia|]. apply appW_cons; [cbn; exact H| apply appW_nil].
Qed.

Theorem fwritex_stderr_proofA : fwritex_stderr_stmt.
Proof.
  unfold fwritex_stderr_stmt, out_stmt. intros St B RB. intros until canary.
  intros SINK SRC BYT BSL -> -> ST LO GLO SPHI TOP SSP MI SEPF SEPB SEPS1 SEPS2 SEPS3.
  intros KH ENV RS1 IN1 RB1 INB RSTK RIMG RSRC RFP RBUF RSH1 RSH2 S47.
  destruct st as [buf st].
  pose proof (rclean_shclean _ _ RS1) as SH1. pose proof (rclean_lt _ _ RS1) as LT1. unfold inreg in IN1. destruct IN1 as [IN1a IN1b].
  pose proof (rclean_shclean _ _ RB1) as SH2. pose proof (rclean_lt _ _ RB1) as LT2. unfold inreg in INB. destruct INB as [INBa INBb].
  pose proof (shclean_app_blk _ _ _ _ _ SH2) as ABB.
  unfold rrng in RSH1, RSH2.
  destruct SINK as (flags & mode & tail & rest & FC & FL32 & FL8 & BUF & LEN & BHI & BGLO). cbn [fst] in FC, BUF, LEN.
  unfold OUT_DEPTH, GLOBALS_TOP in *.
  pose proof SSP as SSP0.
  destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
  assert (LSB : length (zb bs) = length bs) by apply zb_length.
  pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0.
  assert (LZ : 0 <= zlength buf) by (unfold zlength; lia).
  assert (LR : 0 <= zlength rest) by (unfold zlength; lia).
  assert (LS : 0 <= zlength bs) by (unfold zlength; lia).
  (* the lent buffer lies in application memory, above the runtime's cells *)
  assert (BAPP : B + 80 <= KLOW \/ KHIGH <= B) by (unfold app_blk in ABB; lia).
  unfold KHIGH in KH.
  unfold zlength in *.
  set (S := bv_unsigned a0) in *.
  assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
  (* split the lent buffer: [zb buf | rest] *)
  pose proof BUF as BUF0.
  apply (rw_cells_split_CB asegs _ _ [] 80 (zb buf ++ rest) [] [length buf; 80 - length buf]%nat) in BUF; [| cbn; lia].
  cbn [mk_CB_cells app] in BUF.
  rewrite firstn_app, zb_length, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 in BUF by (rewrite zb_length; lia).
  rewrite skipn_app, zb_length, Nat.sub_diag, skipn_O, skipn_all2 in BUF by (rewrite zb_length; lia). cbn [app] in BUF.
  apply (proj1 (rw_cells_app asegs _ _ [_] _)) in BUF. destruct BUF as [BUFa BUFb].
  cbn [cells_size csize Nat.add] in BUFb. rewrite Nat.add_0_r in BUFb. rewrite ?firstn_all2 in BUFb by lia.
  unfold file_cells in FC.
  destruct (80 - Z.of_nat (length buf) <? Z.of_nat (length bs)) eqn:CMP.
  - (* no room: tail call __stdio_write = writev(2, [buf; bs]) *)
    pose proof (proj1 (Z.ltb_lt _ _) CMP) as CMP'.
    eapply implAM_evt.
    { eapply (fwx_nofit RNG) with (lo := lo);
        [ exact FC | exact EA0 | reflexivity | reflexivity | lia | lia | lia | lia | lia | reflexivity | exact ST | lia | lia
        | exact MI | lia | exact RSTK | exact RFP ]. }
    cbv beta. intros ms1 PO.
    destruct PO as (t0' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & ST1).
    transport_after_call asegs m m1 MU1 WM1.
    unfold implAM, OUT_stderr. cbv beta iota zeta. unfold INTERNAL_BUFSIZ, zlength. rewrite CMP. cbv iota.
    eapply ITreeAU2.implF_ebind.
    { apply implAM_unfold.
      eapply (stdio_write_spec (St:=St) RNG) with (B := B) (fd := 2) (Fp := RSTDERR) (buf := buf) (s := bs) (S := S)
        (lo := lo) (canary := canary) (wend := B + 80) (bufsize := 80) (mode := mode) (lbf := 0xffffffff) (tail := tail)
        (flags := flags) (wfn := F_STDIO_WRITE).
      all: first [ (unfold file_cells, zlength; eassumption)
                 | (eapply CB_prefix_bytes_at; [exact BUFa|]; rewrite <- zb_to_bytes, firstn_all; reflexivity)
                 | (rewrite <- zb_to_bytes; eassumption)
                 | reflexivity | eassumption
                 | (split; eassumption)
                 | (right; unfold zlength; split; lia)
                 | (eapply rng_sub; [exact RBUF| unfold zlength; lia| unfold zlength; lia])
                 | (unfold STDIO_WRITE_DEPTH, GLOBALS_TOP; lia)
                 | (unfold got_ssp, ssp_guard; lia)
                 | (unfold zlength; lia)
                 | match goal with |- ?g => idtac "NOFIT-OPEN:" g; fail 1 end ]. }
    intros [[] st'] RNG' ms' (-> & PO). cbn [fst snd] in PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & -> & MU2 & WM2
                    & MI2 & ST2 & FC2 & SSP2 & ->).
    unfold STDIO_WRITE_DEPTH in MU2.
    apply ITreeAU2.implF_ret_ok. cbn [snd]. apply evtF_done. split; [reflexivity|]. cbn [fst snd].
    pose proof (rw_cells_transport asegs _ m1 m2 _ _ BUF0 MU2 WM2 ltac:(cbn; lia)) as BUF2.
    pose proof (bytes_at_transport asegs _ m1 m2 _ _ SRC MU2 ltac:(cbn; rewrite LSB; lia)) as SRC2.
    unfold out_post, SR. do 16 eexists. split; [reflexivity|].
    split. { apply (munch_trans _ m m1 m2).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WM1 | exact WM2] |]. split; [exact MI2|]. split; [exact ST2|].
    split.
    { (* SINK_stderr B m2 ([], st') *)
      exists flags, mode, tail, (zb buf ++ rest). cbn [fst].
      split. { change (zlength (@nil Z)) with 0. rewrite Z.add_0_r. exact FC2. }
      split; [exact FL32|]. split; [exact FL8|].
      split; [cbn [zb map app]; exact BUF2|].
      split; [| split; [exact BHI| unfold GLOBALS_TOP; lia]].
      unfold zlength. cbn [length]. rewrite length_app, zb_length. lia. }
    split; [exact SSP2 | exact SRC2].
  - (* room: memcpy into the lent buffer *)
    pose proof (proj1 (Z.ltb_ge _ _) CMP) as CMP'.
    unfold implAM, OUT_stderr. cbv beta iota zeta. unfold INTERNAL_BUFSIZ, zlength. rewrite CMP. cbv iota.
    apply ITreeAU2.implF_ret_ok.
    eapply evtF_mono.
    { eapply (fwx_fit_plain RNG ra sp gp tp t0 t1 t2 s0 s1 a0) with (lo := lo) (cap := (80 - length buf)%nat) (src := zb bs) (S := S)
        (Fp := RSTDERR) (wend := B + 80) (wpos := B + Z.of_nat (length buf)) (junk := rest)
        (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs)
        (SLO2 := r_lo RB) (SHI2 := r_hi RB) (RLO2 := r_rlo RB) (RHI2 := r_rhi RB);
        [ exact FC | exact BUFb | lia | exact SRC | rewrite LSB; reflexivity | exact EA0 | reflexivity | reflexivity | .. ].
      all: first [ exact ST | exact MI | exact ENV | exact SH1 | exact SH2 | exact RSTK | exact RIMG | exact RSRC | exact RFP
                 | exact RSH1 | exact RSH2
                 | (apply ashsafe_stderrA; lia) | (apply appW_stderrA; unfold KLOW, KHIGH in *; lia)
                 | (eapply rng_sub; [exact RBUF| lia| lia])
                 | (unfold KHIGH; lia)
                 | lia
                 | match goal with |- ?g => idtac "FIT-OPEN:" g; fail 1 end ]. }
    cbv beta. intros ms' PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2
                    & ST2 & FC2 & DST2 & SRC2).
    split; [reflexivity|]. cbn [fst snd].
    unfold out_post, SR. do 16 eexists.
    split. { reflexivity. }
    split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
    assert (GOT2 : rw_cells asegs m2 (addr! got_ssp) [C8 (Z_to_bv 64 AddrAU.d___stack_chk_guard)]).
    { eapply (rw_cells_transport asegs _ m m2); [exact GOT | exact MU2 | exact WM2 | cbn; lia]. }
    assert (GUARD2 : rw_cells asegs m2 AddrAU.d___stack_chk_guard [C8 canary]).
    { eapply (rw_cells_transport asegs _ m m2); [exact GUARD | exact MU2 | exact WM2 | cbn; lia]. }
    assert (BUFa2 : rw_cells asegs m2 B [CB (length buf) (zb buf)]).
    { eapply (rw_cells_transport asegs _ m m2); [exact BUFa | exact MU2 | exact WM2 | cbn; lia]. }
    split.
    { (* SINK_stderr B m2 (buf ++ bs, st) *)
      exists flags, mode, tail, (skipn (length (zb bs)) rest). cbn [fst].
      split. { unfold zlength. rewrite length_app, Nat2Z.inj_add, Z.add_assoc. unfold file_cells. exact FC2. }
      split; [exact FL32|]. split; [exact FL8|].
      split.
      { assert (J : rw_cells asegs m2 B ([] ++ [CB (length buf) (zb buf); CB (length (zb bs)) (zb bs);
                                                CB (80 - length buf - length (zb bs))%nat (skipn (length (zb bs)) rest)] ++ [])).
        { cbn [app]. apply (proj2 (rw_cells_app asegs _ _ [_] _)); split; [exact BUFa2|].
          cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
        apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
        rewrite zb_app, <- app_assoc. rewrite LSB in J |- *.
        replace (length buf + (length bs + (80 - length buf - length bs + 0)))%nat with 80%nat in J by lia. exact J. }
      split; [| split; [exact BHI| unfold GLOBALS_TOP; lia]].
      unfold zlength. rewrite length_app, length_skipn, LSB. lia. }
    split; [split; [exact GOT2 | exact GUARD2] | exact SRC2].
Qed.

(* ================================================================= *)
(** ** stderr's sink in AsanW/F_printf_iface3's three-region form (AsanW/F_printf_core.printf_core_proof3's): the third
       region is the lent buffer again, stderr having no destination of its own *)
(* ================================================================= *)
Lemma land_mod_lowA : forall f c k, 0 <= k -> 0 <= c < 2^k -> Z.land f c = Z.land (f mod 2^k) c.
Proof.
  intros f c k Hk Hc. rewrite <- (Z.land_ones f k) by lia. rewrite <- Z.land_assoc, (Z.land_comm (Z.ones k) c), Z.land_ones by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma file_cells_flags_byteA : forall m A flags wend wpos wbase writefn buf bufsize fd mode lbf tail,
  rw_cells asegs m A (file_cells flags wend wpos wbase writefn buf bufsize fd mode lbf tail) ->
  rw_cells asegs m A [CB 1 [Z_to_bv 8 (bv_unsigned flags)]].
Proof.
  intros until tail. intros FC. unfold file_cells in FC.
  apply (proj1 (rw_cells_app asegs m A [_] _)) in FC. destruct FC as [F0 _].
  pose proof (rw_cells_recast3 m A _ [CB 1 [Z_to_bv 8 (bv_unsigned flags)]; CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned flags) 8))] F0
                ltac:(cbn; repeat split) ltac:(reflexivity)) as F1.
  apply (proj1 (rw_cells_app asegs m A [_] _)) in F1. exact (proj1 F1).
Qed.

Section StderrSink3A.
  Context {St : Type}.
  Variable B : Z.

  Lemma stderr_sink_frame3A : sink_frame_stmt3 (St:=list Z * St) RSTDERR B 80 B 80 (SINK_stderr B).
  Proof.
    unfold sink_frame_stmt3. intros W m m' [buf st] (flags & mode & tail & rest & FC & FL32 & FL8 & BUF & LEN & BHI & BLO) MU WM D1 D2 D3.
    exists flags, mode, tail, rest.
    split; [|split; [exact FL32 | split; [exact FL8 | split; [| split; [exact LEN | split; [exact BHI | exact BLO]]]]]].
    - eapply rw_cells_transport; [exact FC | exact MU | exact WM |].
      eapply Forall_disjoint_from; [exact D1 | lia | cbn [cells_size file_cells csize Nat.add]; lia | cbn [cells_size file_cells csize Nat.add]; lia].
    - eapply rw_cells_transport; [exact BUF | exact MU | exact WM |].
      eapply Forall_disjoint_from; [exact D2 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia].
  Qed.

  Lemma stderr_sink_flagsA : sink_flags_stmt (St:=list Z * St) RSTDERR (SINK_stderr B).
  Proof.
    unfold sink_flags_stmt. intros m [buf st] (flags & mode & tail & rest & FC & FL32 & _).
    exists (Z_to_bv 8 (bv_unsigned flags)). split; [eapply file_cells_flags_byteA; exact FC|].
    rewrite Z_to_bv_unsigned. change (bv_wrap 8 (bv_unsigned flags)) with ((bv_unsigned flags) mod 2^8).
    rewrite <- land_mod_lowA by lia. exact FL32.
  Qed.
End StderrSink3A.

Lemma topok_noneA : topok_stmt TOPOK_none.
Proof. intros a b _ _. exact I. Qed.

(** an out() contract with the sink's two regions gives the three-region one whose third region is the second *)
Lemma out3_of_outA : forall {St} Fp B BS RB (SINK : mem -> St -> Prop) TOPOK (OUT : list Z -> M St unit),
  out_stmt Fp B BS RB SINK TOPOK OUT -> out_stmt3 Fp B BS B BS RB RB SINK TOPOK OUT.
Proof.
  intros St Fp B BS RB SINK TOPOK OUT H. unfold out_stmt3. intros until canary.
  intros SNK SRC BYT BSL A1 A2 ST LO GLO SPHI TOP SSP MI SEPF SEPB SEPD SEPS1 SEPS2 SEPS3 SEPS4 KH ENV RS1 IN1 RB1 INB RD1 IND
    RSTK RIMG RSRC RFP RBUF RD RSH1 RSH2 RSH3 S47.
  eapply implAM_mono.
  { eapply (H RNG rs); eassumption. }
  cbv beta. intros [] st' ms' PO. unfold out_post in PO. unfold out_post3.
  destruct PO as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & EMS & MU & REST).
  exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [exact EMS|]. split; [| exact REST].
  eapply munch_weaken; [| exact MU]. unfold sub_fp, SR, SR3. cbn [outside].
  (*                the DUA text's `intros; tauto.` (28.3 s DUA / 25.8 s u AU) as a direct closer *)
  intros x Hx; decompose [and] Hx; repeat split; first [assumption | exact I].
Qed.

Theorem fwritex_stderr3_proofA : forall (St : Type) (B : Z) (RB : region),
  out_stmt3 (St:=list Z * St) RSTDERR B 80 B 80 RB RB (SINK_stderr B) TOPOK_none OUT_stderr.
Proof. intros St B RB. apply out3_of_outA. exact (fwritex_stderr_proofA St B RB). Qed.

End CANSEC1.
