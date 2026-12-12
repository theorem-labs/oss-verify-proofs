(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (         ,           ,                 ):                (         ) with the AddrA qualifier; REVIEW line 38 -> (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x100) <= wpos; REVIEW line 38 -> [(AddrA.d___stderr_FILE + 40, AddrA.d___stderr_FILE + 48); REVIEW line 45 -> [(AddrA.d___stderr_FILE + 40, AddrA.d___stderr_FILE + 48); REVIEW line 158 -> rw_cells asegs m2 (addr! got_ssp) [C8 (Z_to_bv 64 AddrA.d___stack_chk_guard)]; REVIEW line 160 -> rw_cells asegs m2 AddrA.d___stack_chk_guard [C8 canary]. Code offsets are kept because             marks the function equal (api-driver.asan vs 17b); data values by the       lemma / definition they meet (Stdio_kit.ashsafe_cons_high, AsanW/F_syscalls got_ssp / ssp_guard). Lib/AddrEval imported for addr! (and D17b.DUA.AddrA required). (Line numbers as in the retarget_r5 report.) Relabel otherwise: the statements are the 11-15 ones with r2 values. *)
(* reloc14 e24246cfdf5087e3214a5b8b11c47d5b *)
(*         (B7 AFPR,           , DEV): AsanW/F_printf_iface.fwritex_stderr_stmt proved on the set-16 dsl ASan image:
   musl's __fwritex (AddrA.f___fwritex) as printf_core's out() while stderr lends vfprintf's 80-byte internal buffer
   (SINK_stderr B), against OUT_stderr. A chunk that fits is copied into the buffer (AsanW/F_fwritex_gen.fwx_fit_plain,
   through ASan's memcpy interceptor: the chunk's clean region rs and the buffer's, RB); otherwise __fwritex tail-calls
   f->write = __stdio_write (fwx_nofit, then F_stdio_write.stdio_write_spec), which writes the buffered bytes and the
   chunk. The twin of U's                    , in                       's footprint form. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_syscalls. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_printf_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_stdio_write. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_fwritex_gen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import MonadF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import Shadow SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_fwritex_stdout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import Stdio_kit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_printf_iface3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_AFwritexSeA () := KReplay.lz_vm "##S}I47Corelib7Numbers7BinNums1Z00I<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr25AsanW9Stdio_kit6region00I45stdpp9bitvector;definitions2bv00K!th=N02!sD=8positive!sKI3!ux,4Init9Datatypes6opt!t{&!sH:4list00C9!vDUSpec5Monad1M!t-=unit00C!wLh>F_printf_iface8out_stmt!u4WLibA5ExecF9foot!s~$C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!w_G1!tgV3Lib3Mem8bytes_at!vYi4AImg5asegsC!zw@;bv_unsigned!u5V6Common<F_fmt_fp_lib2zb!y6,5Lists7ListDef6Forall!z_45Logic3and00C56Stdlib6ZArith6BinInt1Z2le!|p>Z01!s`>t!s`@2!{v[6Prelim7zlength!tO<3pow!ui82eq00!whA7Z_to_bv!ysZ5Frame3stk!tl=sub!}hx9OUT_DEPTH!t,i:StdioFiles;GLOBALS_TOP!t't9ssp_cells!~0^7mem_inv!xf9or!{P>3add!#5;Z6Shadow5KHIG!w=j!#;T,ashenv!s}trclean!s}s5inreg!#8|`3rng!tfs4r!s{l6MonadF;implAM_mono!#<j|pos!#:=i?!t+139!t,'3!}#Z6MState2MS!#5}`mkRK!#B<B2!t1Z8PropExec7seg_romI!#?f9?!s<2>Riscv!sE+=machine_state!#EM-!#Bk71!#9o9x!#D5W!w3-6ret_pc!w7`5munchK!#F,@2!#EE<prod!ux?!sF$1!{yx2SR!uqaw!}dm!|^33SR3K!xe;1K!#B[;1!uH`<!x;$_weakenC!t38not!zM84True00!s[87and_ind!sC86or_ind!s{85Fals!s|;9!sC$_indK!t_=!v-a7outside!{EB!t3a6sub_fp!#7>}stmt3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.

(** the memcpy interceptor's window facts for stderr's FILE (its lock word) and a chunk in the lent buffer *)
Lemma ashsafe_stderrA : forall wpos l, (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x100) <= wpos -> ashsafe [(AddrA.d___stderr_FILE + 40, AddrA.d___stderr_FILE + 48); (wpos, wpos + l)].
Proof.
  intros wpos l H. apply ashsafe_cons_file; [lia| lia|].
  apply ashsafe_cons_high; [lia| apply ashsafe_nil].
Qed.

Lemma appW_stderrA : forall wpos l, (wpos + l <= KLOW \/ KHIGH <= wpos) ->
  appW [(AddrA.d___stderr_FILE + 40, AddrA.d___stderr_FILE + 48); (wpos, wpos + l)].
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
    assert (GOT2 : rw_cells asegs m2 (addr! got_ssp) [C8 (Z_to_bv 64 AddrA.d___stack_chk_guard)]).
    { eapply (rw_cells_transport asegs _ m m2); [exact GOT | exact MU2 | exact WM2 | cbn; lia]. }
    assert (GUARD2 : rw_cells asegs m2 AddrA.d___stack_chk_guard [C8 canary]).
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
  ltac2:(KReplay.run1z (kr_t_AFwritexSeA ()) [] "#+smp%1p%2p%3p%4p'2p'3p200g0000S10Q!s%$g000NS11g001gS12g002JS13g002hS14Q!s%1g003MS15O1O1O1S16!s,%7O1S18O1S19O1S1:g0042Q12Q13Q!sJ%O1pB1!tG$;f5p-0!s4%!s+%Q10!s8+g004TS1<Q10O1g0054f7g0064S1=O2!sJ+6Tf7f6f5f4f3f2f1f0O8g0082Q11Q1:!s%}g009:Q!v>$9fS1>!v5$!v,$S1?O1Q1:O!uo+7O1O1Q1;f\Q!uG&!w:$:f[f4f3O2g00:KS1@g00;OS1Af5g00<`S1BQ19fM!sG$=JS1Cf3O1O4g00>T!w|+?5S1Dg00?PS1Eg00?lf0!sX$@JS1Ff0g00@fS1G!x%'8!tr%HO1O2O2i201cpB0120f4O3Q1Fg00ADS1IQ10f5!so$BKS1JQ!sh&!uY&K!s6$>!s%-!s?&L!xS%O2!sa%hS1MQ1:fOg00CBS1NQ19Q!t'%6O2O2O3Q!sG&Q!sB$fdO2O3g00ChS1OQ1Af:f7Q!v#%ZO2O4Q1Ef8g00DiS1P!s?&[!t:$EFO2O2Q!u{$Fef9O2Q1F!sH&]O2S1QQ1JQ!u03?!t~&1O2S1RO2fd!sY&^O2S1S!z:$HBS1Tf?f;!t6$I]S1UQ1Af@!s5$J`S1V!tD%K:S1WflQ!w3,4Q!y0&!v5'!|=&XO2f>!t{$!t<&aO2fl!u6%V!s<$WflfkO2f?!sL/b!sL5mflO2f@!sL/cO2S1Yfm!sO0!sB&\O2S1Z!wH&BO2O2fA!sb/dO2Q1Z!s`2Q!sV&C!sV$p!sV&WfpQ1XO2Q1Q!sV2S!sV&D!sV3foO2Q1S!tg7_O2S1[!s_&E!s_$q!s_+q!sk%[!xO,KWfE!wE$L\fI!wk$N3S1\fJfl!s=$OJS1]fmQ1Y!sy&I!z&%\fLftO2Q1]fufwfv!s:%Nfv!s:%wfyfx!z>$P`S1^fsfMQ!y}+pO2fM!sm%^ft!xT1!s%2H!x]/!s$%!sV@!s%2>!s+4!s>+5!y_1_!t75!s$4!t~$u!u;&jO2!v0&P!uA'vf~Q1X!s2%wf~f}!s1%xp+01@f~!v,$QbS1`!v;$2Q1`fz!sB$!s2%{p+01!y['!x='q!t5+W!w{%R!w]$S7p+01GQ1=f}!t,%XO1fYg00TPS1a!sC$p+01Fp+01Ep+01Dp+01Bf{fzfyfxftfsfjfifhfgfffefdfcfbfaf\f[!tH&rO2S1bfXfWfVfZOLg00UnS1c!t&;!t4T!t&,Ng00WNS1dg00XOS1e!sg+wfvfu!sm$rfqfpfofnfmflfk!s}8`f_f^f]OOf\!#5\$!yB=!y&+>!s2'!xpA2f[g00YPQ1:O1S1ffZg00Z2S1gQ1AO1O7f~f}f|!u/af\f[fZfY!v7&UfTfSfRfQfPfOfNfMfLfKfJfIfHfFfEfDfBfAf@f?f>f;f:f9f8f7f6f4f3f1f0OxQ1=Q1=p+01Ig00[:S1hQ!y3%Kp+01J!s@$p+01H!x>+@!u>&xfw!u$8`f_!y6&vO2S1i!u%&^!#>r%OQ!y7%L!t36!s0,!yU$A!t=,yfx!v?8af`!t;&wO2!v=&_!#@-$OQ!#@I$i213ms'pB1121i222!s2&2f0!uO$Q!ui+!ud2!tR$E!w|+wfv!wf8_f^!tQ&uO2S1j!wg&]g00\AS1k!ul%g00\aS1l!#@d&!s/~!s/I;!s%$DQ1MQ1hfAQ1dQ1ep+01Pp+01Op+01Np+01M!yS$=!v9,f<!ya05!{=8!#DR%OOfpg00];S1m!t&$O1foQ1ff0Q!{}+O3Q1Dg00^@S1ng00_CS1og00_c!#BW$O2S1pg00`CS1q!s9%fk!w8%!tx$O2S1rO4g00`cS1sp+01Zp+01Yp+01XO3O3fnf0!t4'b;S1tQ1A!s:+Q!#?H$!t5$u!s6$O!s6$fkQ1rO4Q!#4_$Vf0fBO2!sF$Tf0!#8&$@!sO$!tY,GO2Q1CflO1O4O2!s$/i232m'pB0123O2i242t6!s4$4O2i252t5!s4$5O2i262t4!s4$6O2i272t3!s4$7O2i282a7!s4$8O2i292a!sl%9O2i2:2a!sl%:O2i2;2a!sl%;O2i2<2a!sl%<O2i2=2a2!s4$=O2i2>2a1!s4$>O2i2?2a0!s4$?O2i2@2t!sP%@O2i2A2t!sP%AO2i2B2t!sP%BQ!{=~!{=aB!{=,Q!{B2!{=,!~U%!{=3p!#5A,!{B/!{@,qQ!{;%QO1fp!{;7Q1nQ1oQ1pQ!zw+l!yD,PO2S1v!zw$c>S1wp+01[!z|1!s0%O5O3fo!zm+!z|$!s5,!zr0lQ1v!zr+Wf0fC!zr-k!zr7H!zr%m!zr5!zl'!zf'!z`'!zZ'!zT'!zN'!zH'!zB'!z<'!z6'!z0'!z&'!y|'!yv'!yp'!yj%O2f0!y%j!yhpC!yh,Rp!ym1!yh,!#:u$!yh7!#:q,!ym/!yk,r!yk&RO1fq!ykJm!x=,QO2S1xO4Q!#5_$\p!yk+O3O3fp!y\1p!y\9mQ!si%!y\$Xf0fD!y\-l!y\7I!y\%n!y\~!y\R!yO~!yOYD!yO,S!yT2f@!yO'!#AK$!yO7B!yT<!yR,s!yR&SO1fr!yRJn!x3,RO2S1y!yR+]p!yW+!yR$q!yR1q!yR9nQ!si%!yR$Yf0fE!yR-m!yR7J!yR%o!yR~!yRP!yP~!yPK!yY:F!yY,Up+01Tp!yc+!#4&+!#C;%!yY6!wY$Cp!yc<!y_,u!y_&UO1ft!y_Jp!x@,TO2S1zO4S1{Q!#:v$_p+01^p!yl'!s0%O5O3fs!yl1s!yl9pQ1z!yl+[f0fG!yl-o!yl7L!yl%q!yl1S1|O!#:y~!#:y~!#:yl!ylMB!yl~!yl@{!#43%!yO-O3!yE,!x4~!x4=!ww~!wwPG!ww,V!w|2fCf?!ww%!#Fc%!ww6E!w|E!wz,v!wz&VO1fu!~hJq!}<,UO2S1}!#9I'`p!xA+!x<$t!~[1t!~[9qQ!si%!u&$\f0fH!~[-p!~[7M!~[%r!#9I~!#9IF!yH~!yHB!yZCJ!yZ,!#S-$p+01W!xX$!#9A+!#@1$!yZ7!#Xn+!#`q1!yi6!yc,y!yc&YO1fx!ycJt!xD,XO2S1~O4S20!#9M%cp+01bp+0!#Z^$!s0%O5O3fw!yp1w!yp9tQ1~!yp+_f0fK!yp-s!yp/vQ1Cfu!#9C121!#9C~!#9C~!#9Cd!ye1I!ye,!y`-p+01UfEfA!ye%!#Fk%!ye6!y`J}!yb-x!yb&XO1fw!ybJs!yb,WO2S22!#4G'!yZ,`O3O3fv!yU1v!yU9sQ!si%!t~$^f0fJ!yU-r!yU/rQ1Cft!#4=~!#4=@!y5~!y5G!#3t>FfBf>p!#3t~!#3tD20!xv&!#3W,!xv$!#3>$!~F~!~F4!wp~!wp9!x3LN!x3,!#P%,p+01Z!#9%+!~R&!x36!#l^6!xG=!x6-}!x6&]O1f|!~HJx!~H,\O2S23O4!#9%%gp+01fp+0!u@%!s0%O5O3f{!~R1{!~R9xQ!ss%!tu$cf0fO!~R-w!~R/zQ1Cfy!#_>~!#_>~!#_>i!yY1L!yY,!#cp1XfHfDf@p!#FH+!yY6!yOGp!~p+!yY-{!yY&[O1fz!yYJv!yY,ZO2S24!#8{'!u6$dp+01cO3O3fy!yO1y!yO9vQ!si%!tu$af0fM!yO-u!yO/yQ1Cfw!yO~!yO:!y&~!y&>M!y&,!#3X,p+01YfIfEfAp!#LQ'f=!y&5!#3XKp+01B!y&-|!y&&\O1f{!y&Jw!y&,[O2S25!y&+!#3X+d!y&$z!y&1z!y&9wQ!si%!tp$bf0fN!y&-v!#LH6S!#LH$x!y4~!y48!y2~!y20!yVUR!yV,!#CG$p!#Pr'!#:5+!yf&!#3Z5!#{42p!#:I?!yV,p+01B!yY&aO1p+01A!y\J|!x=,`O2S26O4S27!#:>%kp+01jp+01i!s0,O5O3p+01@!yl0!s81!yo0|Q26!yo+gf0fS!yo-{!yo/~Q1Cf}!#LG28O!#:G~!#:G~!#:GQ!yb1O!yb,!#c3+!#4D$fKfGfCp!#S+-!yb4!ySBp!#4D0!#4:,~!y_&^O1f}!y\Jy!y\,]O2S29!#4:'hp!#@v'O3O3f|!#4:0|!yI9yQ!si%!yI$df0fP!yI-x!yI/}Q1Cfz!#40~!#400!xq~!xq5P!xq,!#i'1\fLfHf!v=$!#L-$f@f<!xq3!#3KFp!xv+!#3U0@!xt&_O1f~!xtJz!xt,^O2S2:!xt+ip!xy+!xt$}!xt1}!xt9zQ!si%!u]$ef0fQ!xt-y!#:06V!#:0${!x~~!x~0!x|~!yQbV!yQ,!#DQ,p+01b!#:$+!yf%!#:$6!#k>,p!$--5p!yo1!yQ1F!yQ&e!#:$$E!yTIp!#:S$!x8'dO2S2;O4S2<!#:'%op+01np+0!t+%!s0%!#:'&D!#:'3D!yj8!t4%2;!ym+kf0fW!ym,p!$Ev&!yp&23Q!#C4%!#:42=O!#:4~!#:4~!#:4H!#@gLNfJfFp!#@g+Bf>!#@g~!#@g@27!#3y%!#@J,O3!#@@-!#?6x!wK~!wK+S!wK,!#aZ,p+01_fOfKfGp!#XS+Cf?f;!wK1!}{Bp!wP1!wK1C!wK&b!wK%B!#8`I}!~/,aO2S2>!#8`'lp!wj+!we'A!}z4A!#8f8}Q!so%!}w$hf0fT!#8f,|!#8f6Y!#8f$~!#8f~012<!xty!yRgZ!yR,!#<{,p+01f!#8^+!yl%!#8^6!#jg2p!#8r?!yR1J!yR&i!yR%I!#8^LE!x0,hO2S2?!#^x&23p+022p+021!s0,!#8[&H!y_4H!#8[;EQ!s|%!yb$of0f[!#8[0D!#8[-6!#8[%F!#_/~!#_/~!#_/N!yV1U!yV,!#?1,p!yF$QfMfIp!#Eq+EfAf=!yV1!#?1Kp+01J!yV1E!yV&d!yV%D!yVM@!yV,cO2S2@!#4,'!#?-+l!#4,&C!yL4C!yL<@Q!sr%!yL$jf0fV!#40,~!yI/5!yI&A!yI}!xd~!#Dt>RfNfJp!#Dt+F!#>7%!#Dt~!#Dt;2<!xG&!#DT,!xG'!#D8$!#C7n!w8p!wwp^!ww,!{D%p!#<U'!#85+!#aV$!#856!#c{2p!#8I?!ww1N!ww&m!ww%M!}]MI!}],lO2S2AO4S2B!#88%7p+026p+025!s0,!#88&L!}j4L!}j<IQ2A!}j'23f0f_!#880H!}m/;!}m&J!#Im2C!#8;~!#8;~!#8;7!yS1X!yS,!#tH1dfTfPf!}]$!#EF%HfDf@f<!yS/!#>XFp!$<m+!yS0H!yS&g!yS%G!ySMC!yS,fO2S2D!#82&!#>X$!sJ$o!~i'F!yF4F!yF<CQ!sr%Dp+01mf0fY!yF1B!yF/:!yF&D!#85t!xVuY!xV,!#D5,p!~s$UfQfMp!#J{'!#o\$f=f9!xV,!#D5Kp+01N!xV1I!xV&h!xV%H!xVMD!xV,gO2S2E!xV+!#D5+0!xV'G!xV4G!xV<DQ!sr%!xV$nf0fZ!xV1C!#Jo6_O2!x`&E!x`s!x^g!s/k!yN1b!yN+!|j/!vU%!#9S'!#Sy$!#9S6!#V2,p!$'>5p!#9g0!yN1R!yN%21!yN%Q!yNMM!w{+20O2S2FO4S2G!#9S%;p+02:p+029!s0,!#9S&P!y[4P!y[<MQ2F!#9S'7f0fc!y[1L!#33-?!yQ&N!#9S2HO!#9S~!#9S~!#9S,!yJ1[!#3r+!#sO+!#3|$fWfSf!xL$!#E$%KfG!#W^%!yJ+!#?hAp!$\j1!yJ0K!#3r%j!yJ%J!yJMF!~G,iO2S2I!#3r'4p!#Q3'!#3r&I!y=4I!y=<FQ!sr%!y=$0f0f\!y=1E!y=/>!y=&G!#3hl!xEl\!xE,!#xs1hfXfTfPp!#JL'!#nh$!#>k%!xE&!#E4Fp!$<5+!xE0L!xE&k!xE%K!xEMG!xE,jO2S2J!xE+5!xJ,!xE'J!xE4J!xE<GQ!sr%!xE$1f0f]!xE1F!#996b!#99'H!xOk!xM^!s/t!yF1f!#91+5!|V2!#91+!#Nu$!#916!#Vq2p!#9E?!yF1V!#91%5!yF%U!yFMQ!#91+4O2S2K!#\m'?p+02>p+02=!s0,!#9-&T!yP4T!yP<QQ!s|%!yP$;f0fg!yP1P!~o/A!yF&R!#\m~!#\m~!#\m3!#QsLZfVf!~l$!#E~%NfJ!#Vp'!#Qs~!#Qs72B!#3>%!#QS,!#3>&!#Q7$!#P6X!v_c_!v_,!#]w,p+01kf[fWfSp!#fs+O!#<]/!v_$!#BpAp!vd1!v_1O!v_&n!v_%N!|tMJ!#5i+mO2S2L!#7<'8!w%,!v|'M!|j4M!|j<JQ!sr%!|j$4f0f`!|j1I!#7<6e!#7<'K!|tc!x<U!s/}!y>1j!#74+9!w/2!#74'!#Mm%!#746!#PC2p!#7H?!y>1Z!#74%9!y>%Y!y>MU!#74+8O2S2MO4S2N!#77%Cp+02Bp+02A!s0,!#77&X!yK4X!yK<UQ2M!yK+?!%,?&!yK,T!#77-F!yA&V!#I?2O!#7:~!#7:x!y81a!y8,!um$!#e,,f]fYf!~a$!#Cv%QfM!#U},!y8$!#OLK!v\$!y81Q!y8&0!y8%P!y8ML!}},oO2S2P!#3P'!#OI+8!#3P&O!y'4O!y'<LQ!sr%!y'$6f0fb!y'1K!y'/E!y'&M!#3F\!w{Z!#TN>^fZfVp!#TN+R!#<00p!#TN~!#TN32G!w^&!#T-,!w^'!#Sj$!#RiN!#5dT!s/}!wW1n!wW,=p+02<!uj,!#6f+!#>}$!#6f6!#A6,p!#}N5p!#6z0!wW1^!wW&=!wW%]!|TMY!#6f+<O2S2QO4S2R!#6f%Gp+02Fp+02E!s0,!#6f&\!|a4\!|a<YQ2Q!|a+C!%%/&!|a,X!|a/K!|a&Z!#6f2S!#6f~!#6fo!y/1d!y/,!#Ls$p!}j+f`f\f!|q$!#C?%TfP!#SI-p!#LsIp!$6O+!y/0T!y/&3!y/%S!y/MO!y/,!wC$T!#6]'!{C-!}}'R!xz4R!xz<OQ!sr%!xz$9f0fe!xz1N!xz/J!xz&P!#6]T!wjQe!wj,4!wo2faf]fYp!#H0'!#jT$!#;K+p!#QdNp+01Zf5!wj/U!wj&4!wj%T!wjMP!wj,3O2S2U!wj+!#Qd+<!wj'S!wj4S!wj<PQ!sr%!wj$:f0ff!wj1O!#Gs6k!#Gs'Q!wtS!#73f!s/k!y-1r!y-,Ap+02@p!#Ug'!#7{+!#:r$!#7{5!#B,3p!#87?!}r1b!y-&A!y-%a!y-M]!y-,@O2S2V!#Wq'Kp+02Jp+02I!s0,!#7x&`!y84`!y8<]Q!s|%!y8$G!%#Z&!y8,\!}|/M!y-&^!#Wq~!#Wqt!xx1g!xx,!$$/+!#32$fcf_f!~9$!#B^%WfS!#Sy-p!#MNDp!$T_17!xx/W!xx&6!xx%V!xxMR!xx,5O2S2W!#3$'!{/-!#3$&U!xn4U!xn<RQ!sr%!xn$<f0fh!xn1Q!xn/L!xn&S!xnM!wYHh!wY,!$+g14fdf`f\p!}9+!#hv$!#<I+p!#R-Ip!$4a+8f4!wY,X!wY&7!wY%W!wYMS!wY,6O2S2X!wY+!#3g,!wY'V!wY4V!wY<SQ!sr%!wY$=f0fi!wY1R!#7[6n!#7['T!wcK!#6ux!s/Y!x~1v!x~,Ep+02!#EE$p+02B!#7S+!#;a$!#7S6!#>72p!#7g?!#7S0f!x~&E!x~%e!x~Ma!x~,DO2S2Y!#7S'Op+02Np+02M!s0,!#7S&d!y04d!y0<aQ!s|%!v-$K!$~+&!y0,`!}c/Q!x~&b!#7S~!#7Sk!#^%Lffbf^!xK,!#h2$!#Rv+p!#^%T:f6!#^%Z2N!~R&!#]a,!~R'!#]E$!#\D8!us?k!us,:!ux2fgfcf_p!#q<+[!#:A0p!#Q#D!ux2f;f7f3!us'[!us&:!us%Z!{dMV!{d,9O2S2Z!#5d'!}s-!v8'Y!{Z4Y!{Z<VQ!sr%!sm$@!%`L&!{Z,U!#5d521!#5d'W!{dC!#58~!#58-!s/G!xv1z!xv,Ip+02Hp!#Ty'!#5\+!z1%!#5\6!|B-p!#wg5p!#5p0!#5\0j!xv&I!xv%i!xvMe!wK,HO2S2[O4S2\!#5_%Sp+02Rp+02Q!s0,!#5_&h!y'4h!y'<eQ2[!y'+O!$yG&!y',d!#5_-V!xy&f!xy3S2]!}P5!s-$!#5b~!#5b;!xl1m!xl,!#\o,p+029fifefap!#AZ+]fY!#R'-p!#\oNp+01b!#g&$!xl']!xl&<!xl%\!xlMX!xl,;O2S2^!~d+!#\l+D!~d'[!x_4[!x_<XQ!sr%!x_$Bf0fn!x_1W!x_/U!x_&Y!~Z=!w76!#a,>jfffbp!#a,+^!#9l0p!#a,T!#{H$2!#a,V2R!vr&!#`e,!vr'!#`I$!#_H-!#4|~!#4|@!#56B~!w7,Mp+02Lp!#R7'!#56+!uU%!#566!{|3p!#5J?!#560n!w7&M!w7%m!{HMi!{H,LO2S2_!#Cl'Wp+02Vp+02U!s0,!#53&l!{R4l!{R<iQ!s|%!{R$S!s:%@!{U1h!{U/Y!{U&j!#564`!{X,!s-$!#56~!#56=!xc-p!xc,!$0]1<flfhfdp!#@{+`f\!#OU-p!#YtIp!$,F+!$9u$4!xc%`!xc&?!xc%_!xcM[!xc,>O2S2a!#5,'!#=/,!}9'^!xY4^!xY<[Q!sr%!xY$Ef0!&@X$!xV,Z!xV/X!xV&\!#5,4!v~,q!v~,@!w'2fmfif!#Gz,!#d>$!#9/+p!#]yNp+01f!#y3&!v~%a!v~&@!v~%`Q1ff1!v~H\!v~,?O2S2b!v~+!#]y+H!v~'_f1!v~2!s8,UQ1Af1!v-&!w,$!#:`%!sy%!w,$Ff1!%X$$!w,$!sF$[!w,+1!tX,7!#Dr']!w73!#6R~!#6R_p!$Xi$!xp'Qp+02Pp!#Q9'!#6U+!vv%!#6U6!yL3p!#6i?!#6U/22!xp&Q!xp$21!|pM!&+-+2PO2S2c!#6U'[p+02Zp+02Y!s0,!#6U%20!|z3!s8-!|z3mQ!s|%!xs$W!s:%D!|}1!&+G-2[!xl&!&+@3S2d!#6U~!#6UL!~O$s!x],!$/p+!x3%fofkfgp!#@U+cf_!#P@-p!#XkDp!$I\1!$90%!~O%c!x]&B!~O%bQ1ff3!x]H_!x],BO2S2e!~O+!#>H,!~O'b!&[r$!~O-!s8,!~O$4!~O/4!t-%!sy%!xZ$If4!%QT$!xW$!sF$^!xW+4!tX,:!~O+`!~O5!u?:`!se,CO2S2f!u?+!#[6+L!u?'cf5!u?2!s8,!u?$5!u?/5!t-%!sy%!u?$Jf5!%Mi$!u?$!$1%$!u?+5Q2^!u5&a!u51!#4\~!#4\c!%xX+!#Am$Tp!#P6'!#4\+!vj%!#4\6!#V[,p!#r95p!#4p0!#4\06!z}&U!#4\$5!#4\K2!#8t,TO2S2g!#4\'_p+02^p+02]!s0,!#4\&4!#4\34!#4\:21Q!s|%!uW$[!#4M$H!#4\/20!#4\-_!xj%22!#4\4h!#4\~!#4\L!|M7b!vg,EO2S2i!|M+!#:T,!|M'ef7!|M2ff8!|M/8!|M/8!|n$!t-,FO2S2j!vq+Mf8!%D;$!vn$!$&~$!vn+8Q2a!|Z&d!vn1g00dXS2k!{xm!|_s!%ng+2Xp!#K]0!|_,!#>W$!|_7!$2I1!|nB!|_19!|_&X!|_%8!|_M!#7+,WO2S2l!|_+bp+02ap+02`!s0,!|_'7!|_47!|_<4Q!s|%!uH$^!|_%K!|_13O!#b%5OO2S2m!|l&5!#jj~!#jjVfuQ!zK~!zKJ!zB4!%|:+!#Rt2Tp+01E!zE'!~C%!zE7!z@Lp+02=!zE18!zE&W!zE%7!zEM3!xe,VO2S2n!zE+!z@,_!s0,!zE'6!zE46!zE<3Q!s|%!uM$]!zE%J!zE12!zE7NO2S2o!zE&4!zE~!zEPfq!z=~!z=B!z44H!z4,!z/12Sp!%jb&@!z7%!#L}%!z76!z2Lp+02<!z717!z7&V!z7%6!z7M2!xW,UO2S2p!z7+!z2,^!s0,!z7'5!z745!z7<2Q!s|%!uR$\!z7%I!z711!z77MO2S2q!z7&3!z7~!z7Hfm!z/~!z/9!#F1Np+01Cf~fzp!#F4~!#F4A!#Cw~!#Cw0fi!wT~!wT0!wK4!&I%+!wF22Qp+01Bf}fyp!#N@'fu!wK5!wFLp+02:!wK15!wK&T!wK%4!~HM!|h-SO2S2r!~H+!#JT+\!s0,!~H'3!~H43!~H<0Q2!&k|'2Z!~H%G!~H01!&P>62KO2S2s!~H&1!~H~!~H8fe!yb~!yY8E!yY,!#z71Pp+01Af|fxp!#W4'ftfp!yY3!yTLp+029!yY14!yY&S!yY%3!#^jLo!wy,RO2S2t!yY+!yT,[!s0,!yY'2!yY42!#^j;oQ!s|%!yY$Y!s:%F!yY1n!yY7JO2S2u!yY&0!yY~!yY0fa!yQy!yH4!&cG+!yC22O!#?C${f!$H+,fsfofk!yH1!yCLp+028!yH13!yH&R!yH%2!yHM!&ch+2QO2S2v!yH+!yC,Z!s0,!yH'1!yH41!yH<nQ2!&q,'2X!s:%E!yH1!&d%62IO2S2w!#Ss%!&d/~!yH$f]!y@p!#kBO~fzfvp!#kB+rfnfjff!#kB~!#kB0!#i,lfY!veg!v\4!&zI+!vW/p+02Mf}fyfup!#rk'fq!#t|$fa!v\,!vWLp+026!v\11!v\&P!v\%0!|jMlQ2m!|]+!#nf+X!s0,!#~B&o!|]31o!|]<!s|'!|]$V!s:%C!|]1!&zj62GO2S2x!|]&!&zpsfU!xf^!x]4!'0?+!$F`2Lf|fxftp!#|J'fp!#~[$f`f\!x]'!xXLp+025!x]10!x]&O!#nx$o!x]MkQ2o!x]+!xX,W!s0,!x]'n!x]4n!x]<!s|'!x]$U!s:%B!x]1!'0=-2j!xP&l!xPkfQ!xHU!x?4@!x?,!x:-p+02Kf{fwf!$3{,!#tI$!#t?'!x?$!x:Lp+024!$1G0o!x?&N!x?%n!x?MjQ2q!x?+!#d`1!s0%!x?'m!x?4m!x?<!s|'!x?$!x0&A!x?1i!x?/i!x?&k!x?cfM!x7L!$6LLzfvfrp!$6L+!#:W$b!$:e&p!$6L~!#:Y$!$47KfI!uvC!um1}!um,!uh-p+02Ifyfufqp!#[['!#9h'!$/\%!uhPp+022fM!um/m!um&L!um%l!zrMhQ2s!zr+!#^&1!s0%!zr'k!zr4k!zr<!s|'!zr$R!%nQ&!zo,g!zo/f!zo&i!zoSfE!wg:!w^1|!w^,!$hz1Hfxftfpp!#Y>'!#8i,!%Jc&!wYMp+021fLfH!w^,l!w^&K!w^%k!w^MgQ2u!w^+!#[b1!s0%!w^'j!w^4j!w^<!s|'!ud$Qf0f}!w^1f!w^/e!w^&h!w^KfA!wV1!wM1{!wM,!wH-p+02Gfwfsfop!$_@+!#7w-!%TQ$!wHMp+020!$W+%!wM&k!wM&J!wM%j!wMMfQ2wO4S2y!wP&!#[g1!s0%!wP'i!wP4i!wP<!t#%!wP&P!&+e&!wP,e!#Bq6AO2S2z!w]&g!w]Cf=!wU$!wL1!$Tx>vfrfnp!$Tx+!#7@/fNp!$TxT!$^G%!wL%!$TxD!$Rc+f9g00e2S2{!u-&y!u-,!u%-p+02Efufqf!t$$!#Rq$!#6Y0fM!u%Pp+01n!$|w&!u-%i!u-&H!u-%hQ1ff9!yTHdQ2xO4S2|!yT&!#U@1!s0%O5O3S2}!xA$f9O3S2~!yZ0!s;$!s8$UQ1A!'f]$!ya'9!t4,!ya&Nf9fz!ya+!sF$c!ya+9Q2b!yT&e!yT1S30O2f5Q2{Q2~Q30g00eM!uH&2|!$&#%!u5-O3O3S31Q!u-+!uk$Dg00fWS3!tM%E!t6$f0O2Q1Ff0Q2[!t:$1Q1DQ!sI-2S!sI,1W!s7$Q1XO2S33!sV9R!sV3!$Z[%2S3!uH%1S35!s[$5g00g0S36!u]'g00gLS37!}X/;O3S38!w#,;!w#/;p!}b5;!}b-!$w-$!w#+;Q!}U9!u921f!$DH$Ff1Q2w!u\9T!sI,!u\%T!v4&9!vd;!sV2!#4J%2S3:!sX&!u~'Q!ue/<!ue/<p!#8s4<!#8s,!$u:$!ue+<!#8s9Q37!ue0hf3!tj%3Q2s!wi';!u83V!sL,!u8%V!uh$!sV'<!sV3U!sV3!#@>%!sX+=!sX$=!un$S3>!wO+!tH%<Q!s9&!tX5W!$=^$Ff4!t$&W!tX-!u,5!sS2!$Su%!tU+?!sX$?!wE-7!wB&?O2S3@!wE,?p!#If4!s:$!#If+!$jv$!wH+?!#If7!tq21j!$=e$Ff5Q2q!u<9X!sI,!u<%X!ui>W!sS3!#LL%!sU'!u`,!uS-@p!#QT4!s:$!#QT+!s5$!#QT+@!#QT7!ys22Zf7!t[%7!t[&Z!yM0A!u33Y!sV3!#YQ%!sX+B!sX$B!yM&C!vm5l!sh,2m!v@-AQ3C!tp%!tC4Z!$8`$Ff8!ts'!tH$!tC,D!sX$D!vY&!y9$!vT$!ut$!#d@$S3E!#dC'!s=$!#dC+!#ZB%!vW'CQ!#d64!u;3n!'xw%f9Q2vO!xU8\!sI,!u'%\!y&>[!sS3!#g#%!y&5!u<'Y!$Y>$!#l{+!s5$!#l{+DQ!#ln4!xk3]!#7U$Ff;!tD&!#uB%!vv+F!tv$F!x;&G!u+30!sf,2r!uO9^!t13^!u|/3G!te%F!s]5<!s]%<!s]'!tm$!v-0Q37!w-%Gp!$%y$S3H!v&&!$M$$!v&+GQ!$%o2!t>32f=!t>%=Q2p!u@9`!sI,!ta%`!x>>_!sS3!$+^%!x>5!u%'Hp!$38/HQ!$3'2!x'3a!'}{$Ff?!t1&!$<A%!x'+IQ36!tf34!s[,2l!u19b!s~3b!u^3I!u5-!t3$37Q1TfKp+!%4C$3J!u;&KQ2v!u;&7O1O4!t936!+#+$Ff!&[@+2YO2S3K!ti9d!sV-!ti$d!wI>c!sS3c!uC$!wI6!t}'LQ2t!t}&8O!+/X$giS3L!'zA$p+02f!#?+%M!sJ%2S3NQ!&Km,2[O2S3O!sP$O2S3P!tb38!'cK$FfCQ3O!u,9f!sI-M!sI9e!sI,!te%e!v&$!uP6NQ!u40!sR$O2S3Qp!$}u%3R!u60\O2S3S!u6+T!tH39!'^}$FfDQ3S!tk9g!sI,!tD%g!wj>f!sv-Q!u44R!u40g!te+Up!$U;$S3V!u40]O2S3!sR%O2S3X!t<3:!'Z_$FfEQ3W!t_9h!sI,!tD%h!u4>g!sv-U!u44V!u4+Q2n!+$d$p+02<O2O2p!$vV%3Y!u70^O2S3ZQ2nO2S3[!t=3;fF!t=%FQ3Z!t`9i!sI,!u5%i!u5>h!sS3h!vY&!uA4Y!uA-l!uA,=!uA'jO2S3\!wq,j!|5&]Q2lO2S3^!tI3<!'XC$Ff!%}j+2_!tv;j!sS,3]!un;!sv,!un%!uF$!uA6\!uA,!tH+!tz$_!uN,>!uN0`!uN-!t%$O2S3aQ3_O2S3b!tX3=!'O8$FfH!t-,`!uP;k!sS-!t/$k!wu>j!sS,3a!uN4`!uN,3K!uA,?!uA'kO2S3c!uA,k!uV+dQ3KO2S3e!t?3>fI!t?%!&Ho+2a!tl;l!sS-!t/$l!uA>k!sS,3d!uA4c!sL&?fJO2S3fQ1FfK!tQ,cO2O2S3gfHQ2{!sQ&AfL!sw%!%gj+!#5f$f1f0O4O1i2C3H19pB012Ci2D3H18!s3$DQ3fQ3gg00hES3h!+DF0!t&$nf!v=$i!t,&!uS$o!uS&S3jfE!tU+3!'5_%FfM!sN%30!sN&!tU'!tN'E2H!'zb$EQ3iQ3jQ!tH:LO2S3k!sx-2o!s?$!tJ%lfB!tJ/NO2S3mQ1FfN!tM'!sX$!sS%n!tR3F2H!#[u$FQ3kQ3l!tR9ofMO2S3oQ3nf?!t<,1fOO2S3pQ1FfO!t<&1!tA$!t<%q!t<3G2H!'}h$GQ!ss$!t<32{!y80C!'3E$!uA$!x?'f!y7%S3rO1S3s!yk231!sY-!t^%!z@+S3tO1S3u!sY,3mQ3nO2S3vO1S3w!#F_%xO2Q3rQ37!tT&D!u\%y!u\&!tW'g!zf%hQ!s@%!%ZS,h!x[$6f1O1Q1Ff!&,X,i!sZ&!ue%f0!sI$3hg00hbS3zQ3hf0O2S3{pB212Di2H2H7!s2$Hi2I3H2!+$-$I!vn%f0O!vl%HQ3se!v[$uQ3xQ3t!u3+32!u3%|!wi/2!v1&!u3$|!u3&!s@$3!zh'5!u3-!s@$4!sZ,!u32Q!t|&E!tv%!to;u!to%wQ36Q3vQ37Q3pQ3q!sg$p!tR/2!w|$!tT$4!tT33!sG$!tV14f2!sK%R!ty'!sP$!sK11!sK$3hf1f3!u+&!w4$1O2!u,'212G!s+$F!u?Aweg00iAO4O4O4!s]4!u|%DS3}i2J3H1!+-[$JQ3eQ3}!s2%!#V|$6S3~i2K3H1!+-p$KQ3bQ3~!s2%!sI'40i2L3H1!tK%LQ3^Q4!xq%L!sI+1i2M3H1!+/B$MQ3[Q4!|~%M!sI+2i2N3H1!#3s$NQ3XQ4!~S%N!sI+3i2O3H1!s=%OQ3TQ4!sU%O!sI+4i2P2H!#6<$PQ3PQ4!tB%P!sH&i2Q3H1!tJ%Qi2R2H!#6[$Rf2O5i2S3H1!u2%S!s+$Hf2!vs&Pi2T2H!u}%T!s<+R!s+$G!s6+Hi2U2H!tA%U!s<+T!s+$F!s6+Gi2V2H!t6%V!s<+U!s+$E!s6+Fi2W2H!ty%W!s<&000i2X1x!s;$X!+R>$i]S45!#fA&\!$Iv5SQ33O4!s?6RQ34O4S46!sB&46g00jbQ1pO1S47O3!s$%f0O2Q!t1,y!sp6TQ39!t18SQ3:O4Q!ss'!{2%!#6K%12Xeg00kBQ31Q2}O2ef1O6f0!zt%!s$Ai2Y4RES!vx%Yi2Z2M!v^%Zf1f0O2n201100001012!s/$0!w6&i2[3EM!xM%[!sS'1!sS:!s+$3!sy712X!sy-\3t6!+8w$\!sSE]3t5!sS%]!sSE^3t4!sS%^!sSE_3t3!sS%_!sSE`3a7!sS%`!sSEa3a!uW&a!sSEb3a!uW&b!sSEc3a!uW&c!sSEd3a!uW&d!sSEe3a2!sS%e!sSEf3a1!sS%f!sSEg3a0!sS%g!sSEh3t!tU&h!sSEi3t!tU&i!sSEj3t!tU&j!sS=!+I/%!'->6!s0,Fp+!+JAI!+J7'Q1kf2f1OQei2k2PO!tV$k!s+$1i2l3st!ti%li2m1un0112m010101i2n1a!sB$n!+L4%!+IDh!+I:'f!+Kz0!uqt!$0`%Q!#4x,1!+Kc$!s+$neO:i2o3S4!#<G$oi2p4RS!#Gn%pi2q4RS!#FP%qi2r4RS!#85%ri2s2RD!s2$si2t4RBUF!s4$ti2u3RFP!s3$ui2v4RSRC!s4$vi2w4RIMG!s4$wi2x4RSTK!s4$xi2y3IN!sx%yi2z3RD!t9%zi2{3INB!s3${i2|3RB!s@%|i2}3IN!s3%}i2~3RS!s3%~i303ENVpB0130i312KH!s2$1i325SEPS4!s5$2i33!s5$!uh$33i34!s5$!ui$34i35!s5$!s{$35i364SEP!tr$36i374SEP!tf$37i384SEP!uz$38i392MI!s2$9i3:3SS!v-$3:i3;3TO!s3%;i3<4SPH!sN%<i3=3GL!z\$3=i3>2!s2&>i3?2!#96$3?i3@2A!tl%@i3A2A!ti%Ai3B3BSL!s3$Bi3C3BY!sX%Ci3D3!wG&3Di3E3SN!w8$3Ei3F6canary!s6$Fi3G2lo!s2$Gi3H2bs!s2$Hi3I2st!s2$Ii3J1m!s1$Ji3K2fc!s2$Ki3L1!uq%!tQ$2!#?>$!#>\$!#?p$7i3M3s!#@^$3Mi3N3s!#@N$3Ni3O2s9!s2$Oi3P2s8!s2$Pi3Q2s!zW$3Qi3R2s!sp$3Ri3S2s!t&$3Si3T2s!x:%Ti3U2s!x7%Ui3V2s!vF%!#;a$!#As$!#BM$:!s+$;!s+$<!s+$=!s+$>!s+$?i3W2s!tw%Wi3X2s!tv%X!sD$@!s+$A!s+$Bi3Y2tp!sD$Yi3Z2g!s2%Zi3[2s!s2%[i3\2ra!s2$\i3]2r!vt%]i3^3RN!{q$3^g00lF!$RK&!s&$!$CI+;ei3_1!z}%_i3`3OU!xI%`i3a5TOPO!x>%ai3b4SI!xL&bi3c2R!z[%ci3d2BS!s2$di3e1!s=%ei3f2F!tu%fi3g2S!xS%go").
Qed.

Theorem fwritex_stderr3_proofA : forall (St : Type) (B : Z) (RB : region),
  out_stmt3 (St:=list Z * St) RSTDERR B 80 B 80 RB RB (SINK_stderr B) TOPOK_none OUT_stderr.
Proof. intros St B RB. apply out3_of_outA. exact (fwritex_stderr_proofA St B RB). Qed.

End CANSEC1.
