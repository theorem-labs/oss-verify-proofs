(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the node lemmas take the RomBase.sys_rob premise, proved for the close, ioctl, write and openat nodes; open_at now requires the path to end below TASK_SIZE, which read_cstr enforces; imports RomBase and RomWrite). *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/Lib/NodesA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 289 of its 509 lines of code are new or changed and 219 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/Lib/NodesA.v of this fuzz target, with its module paths changed; 128 of its 472 lines of code are new or changed and 165 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import CatSim ExitSim ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Open.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_NodesA () := KReplay.lz_vm "#$GeI47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z00I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state!smM5State5Model00I45stdpp9bitvector;definitions2bv00K!u4=N02!sD=8positive!sKI3C!u7J2Fs2FsC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5RzCPS:mat_stable!xC25Logic2eq!x]>6option!wRS7FdEntry00!uKs6NodesA8open_entK!u0C2!ul83and!tk|7!tk$atC56Stdlib6ZArith6BinInt1Z2le!zA>Z!ytI1!yFy5nretA!t&t!v8$6efferrC!ybP4m_f!|&p2AS8ShapeAlg4TSet!{BK3Run6config!yRu!wD%3AST!}]:x!tB{2rzK!uxV1!vUK<MemImageType7Segment!uC{7tail_okC:!~9x5Rules7AST_off!zTsAsanAcct>H_off_s!vI%!#8gy3HIDC!xfN9cfg_model!#4#ymacct!vq{8restrict!uiO6!ui$!wFz2HZI!#5+y8realizes00C!#;f:3app!}9zrun_cfg!}9~es@!#<R%_transfer!#@Q;3nat!u~45Peano2lt!v><6length!#?F;!#GO$2C!#ED?7Z_to_bv!#>+?1!t2B1!#H[<bool!#6Ht3Mem2wa!#@M;3add!unA;bv_unsigned!#?1x4aregK!#IaC!vz3!#<;$4True01!u:A4BvWf!uz<6of_na!#EU<!wa%2!{j~es=!{j'below!#ED=t!#BPP9TASK_SIZEC!#O/X>ms_svc_pending!#HrC1!|-@3!uP<5ldiffC6!#7xISys2Fs4OpenB!vY$ignored_flagsC!#JF7notC4!tM&5Lists4List2In!tER5Namei>path_has_slash!#P/M8!s`$eqb!tFX;dotdot_path!xCZ6ms_rom!~,o6Common8PropExec7seg!t2s!#5#&8bytes_at!uu^mem!#3V73and!#3q92eq!#NhzA!uH'_app_tai!#Bws!#3t%9!|;$char!#>oyset!xe$!#EdNsys_input!#W@P<SyscallInpu!#KKu7RelSpec:!vQ$reads!tnLMonad7outcom!#^<S=!uN&Effec!#@~5!zf%iff!#8YLpecs<s!s}%_spec!vK{!#Zk$ou!#:EQ8with_fds!#:|Qfd_inser!t=R5m_fdsK!x<Y1!t:Q<!uQ$copyin!tAM!xw7!tGR9errno_re!|eR7MemCopy!#f3Sev!#Uc$!zm76eq_ind!#3{x=ast_node_core!t2y6at_rom!#I6<uni!#XX{:AST_!tO%!#:89x!#KA>!ti$!#:Xy7vm_same!#:Ny<!t,&_ref!#WSy6io_e!#[Gp!u7->!t+%!~_'!t4z?!t4&mk!#32$!t5o!#Yq-<ranges_avoid!#4=PG!#9u&e!tp$_accesse!#Hz88!#35$_r!vNz@!#=j+!uB'!#J749app_nil_!#i\Q;!x^/!s`P>write!v9-!scO:eff_!sg$!#]|y=nretA_!#Ch&!#Rm~!t9&!vcR3RunDspurious_refusal_cfg!{upFO5RzCfg6rz!t&s!w2,Cunique_not_!uH'!~3{7node_ok!t-s!#cI&:rz_silent1!#qUN9sstep_cfg00!#o;N7!s]$to0!t<P!s\+0!u}{!w,w!}S-!#o-$!#>d%!t2y3cp!#3at!#a9$eff0!#IrTlookup!#K1Q!tU&d!#\ZV=openat_errno!#zh{6t_alt2!#i}<sum!$'o36Specif3sig!#HR3!sB&9proj1_si!#`U<!t%$!#Dy2!t%/!#Xi9or!#EW=!s{$2!s_<!$']82or!$'\{@!#E+&!#Q,'!t6sDecodeC!yE0_range!#:&q6FOStepAno!#8v'_sysno!vs85False!#Nb97and_ind!#O#8or!sB<7f_equal!$8X<!$-i+0!tf8!#l4$!te99!u&$!tg=eq_sym!vuy<!sB%!vo$!#BmQ6ENOMEM!s[SACCES!s[SMFILE!tmT!s[$!#4qyA!#zU&_nonemptyK!t8z!#{g+3!uC{5t_alt!#8<}emit!v>~!v>&1!|N85proj1!uS{=!uS%_nil_eq!tO=2!tO{4t_eq!#AEx4cps2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Transfer.
Variable segs : list Segment.
Variable H : word -> bool.
Hypothesis HH : H_off_segments segs H.

Lemma seg_rom_hidden : forall a, H a = true -> seg_rom segs a = None.
Proof.
  intros a Ha. unfold seg_rom. rewrite (memory_read1_hidden segs H HH a Ha). reflexivity.
Qed.

Lemma mrd_restrict : forall m a b, mrd segs (mrestrict H m) a = Some b -> H a = false /\ mrd segs m a = Some b.
Proof.
  intros m a b E. unfold mrd, mrestrict in *. destruct (H a) eqn:Ha.
  - rewrite (seg_rom_hidden a Ha) in E. discriminate.
  - split; [reflexivity| exact E].
Qed.

Lemma bytes_at_restrict : forall m a bs, bytes_at segs (mrestrict H m) a bs ->
  bytes_at segs m a bs /\ (forall i, (i < length bs)%nat -> H (wa (a + Z.of_nat i)) = false).
Proof.
  intros m a bs (H0 & H1 & H2). split.
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. specialize (H2 i Hi).
    destruct (nth_error bs i) as [b|] eqn:E; [|apply nth_error_None in E; lia].
    exact (proj2 (mrd_restrict m _ b H2)).
  - intros i Hi. specialize (H2 i Hi). destruct (nth_error bs i) as [b|] eqn:E; [|apply nth_error_None in E; lia].
    exact (proj1 (mrd_restrict m _ b H2)).
Qed.

Lemma wview_restrict_some : forall m a, wview segs (mrestrict H m) a <> None -> H a = false /\ wview segs (mrestrict H m) a = wview segs m a.
Proof.
  intros m a E. unfold wview, mrestrict in *. destruct (H a) eqn:Ha.
  - rewrite (HH a Ha) in E. exfalso. apply E. reflexivity.
  - split; reflexivity.
Qed.

Lemma wr_at_restrict : forall m a n, wr_at segs (mrestrict H m) a n ->
  wr_at segs m a n /\ (forall i, 0 <= i < n -> H (wa (a + i)) = false).
Proof.
  intros m a n (H0 & H1 & H2). split.
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. specialize (H2 i Hi).
    destruct (wview_restrict_some m _ H2) as [_ E]. rewrite <- E. exact H2.
  - intros i Hi. exact (proj1 (wview_restrict_some m _ (H2 i Hi))).
Qed.

Lemma range_avoids_of_visible : forall a n, 0 <= a -> a + Z.of_nat n <= 2^64 ->
  (forall i, (i < n)%nat -> H (wa (a + Z.of_nat i)) = false) -> range_avoids H (wa a) n.
Proof.
  intros a n Ha Han Hv k Hk. unfold woff. unfold wa. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 64) with (2^64).
  destruct (Z.eq_dec a (2^64)) as [E|NE]; [subst; cbn in Hk; lia|].
  rewrite (Z.mod_small a (2^64)) by lia. exact (Hv k Hk).
Qed.

End Transfer.

Lemma restrict_areg : forall H ms r, areg (restrict H ms) r = areg ms r.
Proof. reflexivity. Qed.

Lemma restrict_svc : forall H ms, ms_svc_pending (restrict H ms) = ms_svc_pending ms.
Proof. reflexivity. Qed.

Lemma vm_same_refl : forall mo, vm_same mo mo.
Proof. intros. repeat split; reflexivity. Qed.

Lemma vm_same_with_fds : forall mo f, vm_same mo (with_fds f mo).
Proof. intros mo f. repeat split; reflexivity. Qed.

Lemma io_eff_mkEffect : forall r ws, io_eff (mkEffect r ws []).
Proof. intros. repeat split; reflexivity. Qed.

Lemma io_eff_copyins : forall R eff, io_eff eff -> io_eff (with_copyins R eff).
Proof. intros R [r ws zs us cs ci] H. exact H. Qed.

Lemma ranges_avoid_nil' : forall H, ranges_avoid H [].
Proof. intros H a n []. Qed.

Section OpenKit.
Variable segs : list Segment.

Definition open_ent (p : list byte) (fs : Fs) : option FdEntry :=
  if (path_max <=? length p)%nat then None
  else match p with
       | [] => None
       | _ :: _ => if path_eqb p dot_path then Some FdDir
                   else match fs_lookup fs p with None => None | Some _ => Some (FdFile p (Z_to_bv 64 0)) end
       end.

Definition open_at (path : list byte) (ms : machine_state) : Prop :=
  ms_svc_pending ms = Some (Z_to_bv 64 56) /\ areg ms 10 = Z_to_bv 64 (-100) /\
  Z.ldiff (bv_unsigned (areg ms 12)) open_ignored_flags = 0 /\ ~ In (Z_to_bv 8 0) path /\
  path_has_slash path = false /\ path_eqb path dotdot_path = false /\
  ms_rom ms = seg_rom segs /\ bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0]).

Lemma cstr_access_len_le : forall str mp a fuel, bytes_in mp a (str ++ [Z_to_bv 8 0]) -> ~ In (Z_to_bv 8 0) str ->
  (cstr_access_len_aux mp (wa a) fuel <= S (length str))%nat.
Proof.
  induction str as [|b str IH]; intros mp a fuel Hin Hnz; destruct fuel as [|fuel]; cbn [cstr_access_len_aux]; try lia.
  - destruct (access_okb (wa a) 1); cbn [negb]; [|lia].
    cbn [app] in Hin. apply bytes_in_cons in Hin as [Hb _]. rewrite Hb. rewrite bv_eqb_refl. cbn. lia.
  - destruct (access_okb (wa a) 1); cbn [negb]; [|lia].
    cbn [app] in Hin. apply bytes_in_cons in Hin as [Hb Hin]. rewrite Hb.
    assert (Hne : bv_eqb b (Z_to_bv 8 0) = false).
    { destruct (bv_eqb b (Z_to_bv 8 0)) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. exfalso. apply Hnz. left. congruence. }
    rewrite Hne. rewrite wa_succ. cbn [length]. specialize (IH mp (a + 1) fuel Hin (fun H => Hnz (or_intror H))). lia.
Qed.

Lemma open_char : forall ms mo path,
  open_at path ms ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  let i := sys_input segs ms (Z_to_bv 64 56) in
  let R := open_reads i (areg ms 11) in
  match open_ent path (m_fs mo) with
  | None => exists e, 1 <= e <= 4095 /\
              forall r, syscall_spec i mo r <-> r = Ok (with_copyins R (mkEffect (errno_ret e) [] [])) mo []
  | Some ent => forall r, syscall_spec i mo r <-> open_out R mo (fun fd => with_fds (fd_insert (m_fds mo) fd ent) mo) r
  end.
Proof.
  intros ms mo path (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp) Hts. cbv zeta.
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  set (i := sys_input segs ms (Z_to_bv 64 56)).
  assert (Hmf : modeled_open_flags (areg ms 12) = true) by (apply modeled_open_flags_rd; exact Hfl).
  assert (Hsp : forall o, syscall_spec i mo o <-> openat_spec AT_FDCWD32 (areg ms 11) (areg ms 12) i mo o).
  { intros o. subst i. rewrite syscall_spec_56 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0.
    rewrite AT_FDCWD32_eq. reflexivity. }
  assert (Hmem : in_mem i = ms_read_byte ms) by reflexivity.
  rewrite <- (wa_unsigned_id (areg ms 11)) in Hsp |- *.
  unfold open_ent. destruct (Nat.leb_spec0 path_max (length path)) as [Hlong|Hshort].
  - replace (path_max <=? length path)%nat with true by (symmetry; apply Nat.leb_le; lia).
    exists ENAMETOOLONG. split; [unfold ENAMETOOLONG; lia|]. intros r. rewrite Hsp.
    apply (openat_toolong_outcome _ _ _ _ _ Hmf).
    unfold read_cstr. rewrite Hmem. apply (read_cstr_aux_toolong_bytes_in path_max path); [exact Hlong|exact Hnz|intros _; lia|].
    apply bytes_in_app in Hin as [Hin _]. exact Hin.
  - replace (path_max <=? length path)%nat with false by (symmetry; apply Nat.leb_gt; lia).
    assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrOk path).
    { unfold read_cstr. rewrite Hmem. apply (read_cstr_aux_bytes_in path path_max); [lia|exact Hnz|exact Hts|exact Hin]. }
    destruct path as [|c path'].
    + exists ENOENT. split; [unfold ENOENT; lia|]. intros r. rewrite Hsp. apply (openat_empty_outcome _ _ _ _ _ Hmf _ Hc).
    + destruct (path_eqb (c :: path') dot_path) eqn:Hdot.
      * apply path_eqb_eq in Hdot. intros r. rewrite Hsp. rewrite Hdot in Hc.
        apply (openat_dot_outcome _ _ _ _ _ Hmf eq_refl Hfl). exact Hc.
      * assert (Hnd : path_is_dirref (c :: path') = false) by (unfold path_is_dirref; rewrite Hdot, Hdd; reflexivity).
        destruct (fs_lookup (m_fs mo) (c :: path')) as [d|] eqn:Hfs.
        -- intros r. rewrite Hsp. apply (openat_file_outcome _ _ _ _ _ Hmf eq_refl Hfl _ d); [exact Hc| discriminate| exact Hsl| exact Hnd| exact Hfs].
        -- exists ENOENT. split; [unfold ENOENT; lia|]. intros r. rewrite Hsp.
           apply (openat_absent_outcome _ _ _ _ _ Hmf eq_refl Hfl (c :: path')); [exact Hc| discriminate| exact Hsl| exact Hnd| exact Hfs].
Qed.

Lemma open_reads_avoid : forall (H : word -> bool) ms path,
  open_at path ms ->
  (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  ranges_avoid H (open_reads (sys_input segs ms (Z_to_bv 64 56)) (areg ms 11)).
Proof.
  intros H ms path (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp) Hvis. unfold open_reads.
  apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  pose proof (cstr_access_len_le path (in_mem (sys_input segs ms (Z_to_bv 64 56))) (bv_unsigned (areg ms 11)) path_max Hin Hnz) as Hle.
  pose proof Hp as (Hb0 & Hb1 & _). rewrite length_app in Hb1. cbn [length] in Hb1.
  rewrite <- (wa_unsigned_id (areg ms 11)).
  apply (range_avoids_of_visible H _ _); [lia| lia|]. intros k Hk. apply Hvis. rewrite length_app. cbn [length]. lia.
Qed.

End OpenKit.

Section Rules.
Variable segs : list Segment.
Variable segtop : Z.
Hypothesis Hwx : wx_segs_nowrap segs.
Hypothesis Hsegs : segs_below_b segs segtop = true.
Local Notation open_at := (open_at segs).

Lemma AST_off : forall A Pm PM c, AST segtop A Pm PM c -> H_off_segments segs (HID A (cfg_model c)).
Proof. intros A Pm PM c (Hmc & _). exact (HID_off segs segtop Hsegs A _ Hmc). Qed.

Lemma ast_exit : forall A Pm PM c code fs,
  AST segtop A Pm PM c ->
  (forall ms, Pm ms -> (ms_svc_pending ms = Some (Z_to_bv 64 93) \/ ms_svc_pending ms = Some (Z_to_bv 64 94))
                       /\ areg ms 10 = code) ->
  (forall mo, PM mo -> m_fs mo = fs) ->
  rz segs c (t_exit (bv_and code (Z_to_bv 64 255)) fs).
Proof using Hwx Hsegs.
  intros A Pm PM [ms mo] code fs (Hmc & HPm & HPM & _) Hm HM tail Htl. cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as [Hsvc Ha0]. rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0.
  pose proof Hmc as (_ & _ & Hh & _). rewrite <- (HM mo HPM), <- Ha0. unfold run_cfg. cbn [cfg_ms cfg_model].
  change (areg ms 10) with (areg (set_rom (seg_rom (segs ++ tail)) ms) 10).
  change (ms_svc_pending ms) with (ms_svc_pending (set_rom (seg_rom (segs ++ tail)) ms)) in Hsvc.
  destruct Hsvc as [Hsvc|Hsvc]; apply (rz_exit (segs ++ tail) _ mo _ Hh Hsvc); unfold is_exit_no; rewrite unsigned_lit by lia; auto.
Qed.

Lemma ast_node1 : forall A Pm PM K KM,
  mat_stable KM ->
  (forall ms mo, AST segtop A Pm PM (mkCfg ms mo) ->
     exists x8, ms_svc_pending ms = Some x8
       /\ forall tail, tail_ok tail -> exists eff mdl,
            (forall r, syscall_spec (sys_input (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) x8) mo r
                       <-> r = Ok eff mdl [])
            /\ vm_same mo mdl /\ io_eff eff /\ ranges_avoid (HID A mo) (syscall_effect_accesses eff)
            /\ K (nretA (restrict (HID A mo) ms) eff) /\ KM mdl) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM HKM Hnode T [ms mo] Hc Hk tail Htl.
  destruct (Hnode ms mo Hc) as (x8 & Hsvc & Hall).
  destruct (Hall tail Htl) as (eff & mdl & Hchar & Hvm & Hio & Hav & HK & HKMm).
  assert (Erm : restrict (HID A mo) (set_rom (seg_rom (segs ++ tail)) ms)
                = set_rom (seg_rom (segs ++ tail)) (restrict (HID A mo) ms)) by reflexivity.
  destruct (RzCPS.ast_node_core (segs ++ tail) segtop A (at_rom (seg_rom (segs ++ tail)) Pm) PM unit (fun _ => [])
             (fun _ => at_rom (seg_rom (segs ++ tail)) K) (fun _ => KM) (set_rom (seg_rom (segs ++ tail)) ms) mo x8
             (fun _ => eff) (fun _ => mdl) (RzCPS.AST_at_rom segtop A Pm PM (seg_rom (segs ++ tail)) ms mo Hc) Hsvc)
    as (nx & Hnd & Hnx).
  - intros []. apply Hchar. reflexivity.
  - intros o Ho. exists tt. apply Hchar. exact Ho.
  - intros []. exact Hvm.
  - intros []. exact Hio.
  - intros []. exact Hav.
  - intros []. exists (nretA (restrict (HID A mo) ms) eff). split; [exact HK|].
    rewrite Erm, nretA_set_rom. reflexivity.
  - intros []. exact HKMm.
  - intros []. exact HKM.
  - intros []. exact (unique_not_spurious _ _ _ _ _ _ Hchar).
  - unfold run_cfg. cbn [cfg_ms cfg_model].
    apply (rz_silent1 (segs ++ tail) _ (nx tt) T).
    + destruct Hnd as [H1 H2]. split; [intros []; exact (H1 tt)|].
      intros e st Hs. destruct (H2 e st Hs) as ([] & -> & ->). exists tt. split; reflexivity.
    + destruct (RzCPS.AST_of_at_rom segtop A K KM (seg_rom (segs ++ tail)) (nx tt) (Hnx tt)) as (c' & Hc' & Hnxe).
      rewrite Hnxe. exact (Hk c' Hc' tail Htl).
Qed.

Lemma ast_close : forall A Pm PM K KM fd,
  3 <= fd < 2^32 -> mat_stable KM ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 57) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ K (nretA ms (eff0 (Z_to_bv 64 0)))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) <> None
                       /\ KM (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo)) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM fd Hfd HKM Hm HM. apply ast_node1; [exact HKM|].
  intros ms mo (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & HK). destruct (HM _ HPM) as (Hlk & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0.
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hl; [|congruence].
  exists (Z_to_bv 64 57). split; [exact Hsvc|]. intros tail _.
  assert (Ea : forall n, areg (set_rom (seg_rom (segs ++ tail)) ms) n = areg ms n) by (intros n; reflexivity).
  exists (eff0 (Z_to_bv 64 0)), (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo). split.
  { intros r. rewrite syscall_spec_57 by reflexivity. rewrite in_a0_si, Ea, Ha0.
    rewrite fd32_id by (rewrite unsigned_lit; lia). apply (close_outcome _ _ _ _ _ Hl). }
  split; [apply vm_same_with_fds|]. split; [apply io_eff_mkEffect|]. split; [apply ranges_avoid_nil'|].
  split; assumption.
Qed.

Lemma ast_ioctl : forall A Pm PM K KM fd,
  0 <= fd <= 2 -> mat_stable KM ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 29) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 21523 /\ K (nretA ms (efferr ENOTTY))) ->
  (forall mo, PM mo -> (exists c, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel c)) /\ KM mo) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.

  intros A Pm PM K KM fd Hfd HKM Hm HM. apply ast_node1; [exact HKM|].
  intros ms mo (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & HK). destruct (HM _ HPM) as ([ch Hl] & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1.
  exists (Z_to_bv 64 29). split; [exact Hsvc|]. intros tail _.
  assert (Ea : forall n, areg (set_rom (seg_rom (segs ++ tail)) ms) n = areg ms n) by (intros n; reflexivity).
  exists (efferr ENOTTY), mo. split.
  { intros r. rewrite syscall_spec_29 by reflexivity. rewrite in_a0_si, in_a1_si, !Ea, Ha0, Ha1.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    apply (ioctl_tty_outcome _ _ _ _ _ _ Hl); [discriminate|]. vm_compute. reflexivity. }
  split; [apply vm_same_refl|]. split; [apply io_eff_mkEffect|]. split; [apply ranges_avoid_nil'|].
  split; assumption.
Qed.

Lemma ast_read_file : forall A Pm PM K KM fd buf count p off data,
  3 <= fd < 2^32 -> 0 < count <= 0x7ffff000 -> buf + count <= 0x800000000000 -> mat_stable KM ->
  rw_pos_einvalb off count = false ->
  let bs := file_read data off (Z_to_bv 64 count) in
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 63) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 buf /\ areg ms 12 = Z_to_bv 64 count /\ wr_at segs (ms_mem ms) buf count
                       /\ K (nretA ms (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) []))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off) /\ fs_lookup (m_fs mo) p = Some data
                       /\ KM (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo)) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM fd buf count p off data Hfd Hcnt Hbuf HKM Hpos bs Hm HM. apply ast_node1; [exact HKM|].
  intros ms mo Hc. pose proof (AST_off A Pm PM _ Hc) as HH. destruct Hc as (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & Ha2 & W & HK). destruct (HM _ HPM) as (Hlk & Hfs & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1, Ha2. rewrite restrict_mem in W.
  destruct (wr_at_restrict segs _ HH _ _ _ W) as [Wf Hvis].
  pose proof Wf as (Hb0 & _ & _).
  assert (Hlen : Z.of_nat (length bs) <= count).
  { subst bs. rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia. }
  exists (Z_to_bv 64 63). split; [exact Hsvc|]. intros tail _.
  assert (Ea : forall n, areg (set_rom (seg_rom (segs ++ tail)) ms) n = areg ms n) by (intros n; reflexivity).
  destruct (wr_at_read_bytes_map (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) buf count (len_word bs)
              (wr_at_app_tail segs tail (ms_mem ms) buf count Wf)) as [w Hw].
  { unfold len_word. rewrite unsigned_lit; lia. }
  exists (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) []),
    (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo).
  split.
  { intros r. rewrite syscall_spec_63 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, !Ea, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true) by (apply access_okb_wr; unfold TASK_SIZE; lia).
    assert (Hcl : Z_to_bv 64 (rw_count_clamp (Z_to_bv 64 count)) = Z_to_bv 64 count).
    { rewrite rw_count_clamp_small by (unfold MAX_RW_COUNT; rewrite unsigned_lit; lia). apply Z_to_bv_bv_unsigned. }
    pose proof (read_file_outcome (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count)
                  (sys_input (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) (Z_to_bv 64 63)) mo r
                  p off data w Hlk Hacc ltac:(rewrite unsigned_lit by lia; exact Hpos) Hfs) as R.
    rewrite Hcl in R. apply R. rewrite in_wmem_si. exact Hw. }
  split; [apply vm_same_with_fds|]. split; [apply io_eff_mkEffect|]. split; [|split; assumption].

  unfold syscall_effect_accesses. cbn [eff_copyins eff_writes app].
  destruct bs as [|b bs'] eqn:Ebs; cbn [delivered_writes write_accesses]; [apply ranges_avoid_nil'|].
  apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
  apply (range_avoids_of_visible _ buf (length (b :: bs'))); [lia| lia|].
  intros i Hi. apply Hvis. lia.
Qed.

Lemma ast_read_dir : forall A Pm PM K KM fd buf count,
  3 <= fd < 2^32 -> 0 < count <= 0x7ffff000 -> 0 <= buf -> buf + count <= 0x800000000000 -> mat_stable KM ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 63) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 buf /\ areg ms 12 = Z_to_bv 64 count
                       /\ K (nretA ms (efferr EISDIR))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some FdDir /\ KM mo) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM fd buf count Hfd Hcnt Hb0 Hbuf HKM Hm HM. apply ast_node1; [exact HKM|].
  intros ms mo (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & Ha2 & HK). destruct (HM _ HPM) as (Hlk & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1, Ha2.
  exists (Z_to_bv 64 63). split; [exact Hsvc|]. intros tail _.
  assert (Ea : forall n, areg (set_rom (seg_rom (segs ++ tail)) ms) n = areg ms n) by (intros n; reflexivity).
  exists (efferr EISDIR), mo. split.
  { intros r. rewrite syscall_spec_63 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, !Ea, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true) by (apply access_okb_wr; unfold TASK_SIZE; lia).
    apply (read_dir_outcome _ _ _ _ _ _ Hlk Hacc). }
  split; [apply vm_same_refl|]. split; [apply io_eff_mkEffect|]. split; [apply ranges_avoid_nil'|].
  split; assumption.
Qed.


Lemma nretA_copyins : forall ms R eff, nretA ms (with_copyins R eff) = nretA ms eff.
Proof. reflexivity. Qed.

Lemma open_at_transfer : forall (H : word -> bool) ms path, H_off_segments segs H ->
  open_at path (restrict H ms) ->
  open_at path ms /\ (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false).
Proof.
  intros H ms path HH (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp).
  rewrite restrict_mem, restrict_areg in Hp. destruct (bytes_at_restrict segs H HH _ _ _ Hp) as [Hp' Hvis].
  split; [|exact Hvis]. exact (conj Hsvc (conj Ha0 (conj Hfl (conj Hnz (conj Hsl (conj Hdd (conj Hrom Hp'))))))).
Qed.

Lemma open_at_below : forall A mo ms path, open_at path ms ->
  (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> HID A mo (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE.
Proof.
  intros A mo ms path (_ & _ & _ & _ & _ & _ & _ & Hp) Hvis.
  pose proof Hp as (Hb0 & Hb1 & _). rewrite length_app in Hb1. cbn [length] in Hb1.
  assert (Hlt : (length path < length (path ++ [Z_to_bv 8 0]))%nat) by (rewrite length_app; cbn [length]; lia).
  specialize (Hvis (length path) Hlt). unfold HID in Hvis.
  apply orb_false_elim in Hvis as [_ Hvis]. apply Z.leb_gt in Hvis.
  unfold wa in Hvis. rewrite Z_to_bv_unsigned in Hvis. unfold bv_wrap in Hvis.
  change (bv_modulus 64) with (2^64) in Hvis.
  rewrite (Z.mod_small (bv_unsigned (areg ms 11) + Z.of_nat (length path)) (2^64)) in Hvis by lia.
  unfold TASK_SIZE. lia.
Qed.

Lemma ast_open_fail : forall A Pm PM (Ke : Z -> machine_state -> Prop) KMe path fs,
  mat_stable KMe -> open_ent path fs = None ->
  (forall ms, Pm ms -> open_at path ms /\ forall e, 1 <= e <= 4095 -> Ke e (nretA ms (efferr e))) ->
  (forall mo, PM mo -> m_fs mo = fs /\ KMe mo) ->
  cps segs (AST segtop A Pm PM) (fun c => exists e, 1 <= e <= 4095 /\ AST segtop A (Ke e) KMe c).
Proof using Hwx Hsegs.
  ltac2:(KReplay.run1z (kr_t_NodesA ()) [] "#%$+p%1p%2p%3p%4p'2g0000S10g000PS11g0010S12Q12O2O!s5$NS13p-0i201xpB1120g002US14p-0!s7%Q12Q!sK$pB100!s+&Q!sG'!s2$0g003KS15g003nS16g004LS17Q!s%$g0051S18O1O1O1S19O1S1:O1S1;O1S1<g005VS1=g006DS1>f!tk%7eS1?g008?S1@g008aS1A!s@$9YS1Bf2f1O2g00;9S1CQ1AO1O3Q13f8f0!sL$;[S1Dg00<6S1Ep,4segsf5f!sL$2Q!sA$=US1Fg00>1S1GQ18O1f0O2Q1Ff0Q1Gg00>OS1HQ!s%B!uO$S1I!uV%!s$1S1JO2O2S1Kf9f1g00?4S1Lf3g00@PS1Mf1O1O2O2!vi%i211e!w=$1!s9,22ms!s:$2Q14!uT%Q1DQ1?Q!vQ$AmS1Nf1O1f5O3f7!sw%!sb'32mo!sb$3g00B`g00D=S1OQ1Og00E2S1Pp,6segtopf=f<f;f0O5!sD%FLS1Q!vH$2!t=$KQ!sS/@f=f0O1f<f1O5O2pB0!u&$g00FfS1R!w5'!tc$!t['42c'!t[$4Q!sH,2f4!sH'!s+%f0Q13Q14!t=2?f>g00H?S1Sf!wl$!tv$Q!tq>Cf@!tq$?!tq1!tJ-1f8!tJ-!tf$0g00I4S1T!yY$J3!yb&KQfDfCfBQ1Sf5f4O2S1Uf3O5g00M6!su&g00N]S1VfDg00P7S1WQ1U!xL%f!uD1EfDfCQ1Sf6f5!u?%!sY$mS1X!sK,FQ1WQ1Sf7f6O2S1YO1S1ZO3Q1DfEg00RIS1[Q1VfFQ1Z!w?$SjS1\Q1Y!tA$1Q1DfDQ1Z!u5$T]S1]fFQ1YO2O2!sT$V6S1^g00WYS1_Q1T!v2'4O3g00X6S1`!s9+Q1Sf8f7O2O3f<O3f0Q!tw/H!tw&9f8O2!};%DfHQ!tl%I!sC&:f9O2S1aO1S1bO2Q1\Q1a!tx,GQ1bO1Q1]fIQ1a!ts%Q1DfI!sm&J!sm&;f:O2S1cO1S1d!sm&c!sm,HQ1d!sm%JQ1c!sk%^Q!uV08O3Q!uQ,8Q1Sf<f;!uQ$@O3f0fK!tA&L!tA&=f<O2S1eO1!t>&e!t>,K!sJ&>f=O2S1fO1!tL%MQ1f!u9'!sn'?f>O2S1g!sJ'NQ1g!tn6<!tn0<Q1Sf@f?!tn$D!tn$N!sv&Af@!w5$!ss$QQ1SfBfA!z'$!vS'RfBO2fCO2S1hf5!t\$Q!#5`+MQ1h!#5a%KfQf1Q1L!s^&TfDO2fEO2Q!#4N2!#4I&!sp1N!s^&SfCO2fDO2!s}+R!s}/UfEO2fFO2S1i!t$:!v+4A!v+0AQ1SfE!t0%fI!zG%!tT+PQ1i!tG+U!tG/XfHO2fI!uF<fMfGf6!uL&?Q1=Q1NfGO1fQO3fSfGO1!sB2HO1fRO3fTfHO!u&5F!u&0FQ1SfJfI!u&$N!u&%!sn'JO1fTO3fWfK!}]$YTQ1Vf\fLO2fMfW!td$5!w21WfM!}W$[BS1jg00[aS1kf0g00\9S1lQ1;!t[$;fXg00\YQ1;g00]9S1mQ1:g00]_S1nO2S1og00^=S1pQ1;O1O3S1qO3!zr%?g00^]S1rQ1Vf^fNg00_=S1sg00`TS1tg00a1S1uQ16Q!#=z&Q19!#;9+vg00a[S1wfOg00c6S1x!sR$H!sO$!#;u%yO1S1zQ1G!s>$y!s;%{g00cYS1|g00d5Q1zQ1{O2dO3S1}!#4g%dXS1~!x5&1!v&$e8S20!#9]+51i!xF$!{X4XfNO3Q1jQ1kf0Q!vK/YQ!ut-Q!uo%_fOQ1sQ1tQ1uQ1vQ1wfPQ1x!tb%Q1|O3S2!ya$Q!t]/Q!tX,!tS%!y54K!y50KQ1SfOfN!y5$S!{92ZfP!u#:\!u#6bfR!u#3SQ!tqGg00eXfafQfRf\f1f0O6g00gC!sq0RQ!wH%Q1~!tX%f\!su$2g00g_O2f2!u/-]fSO3!|A'@Q15Q1vO1S22O1S23g00hWS24f!#<S$i]Q22Q1m!t7$G!yh-!#B/+2S25O2S26!s|+22Q1wfT!wW'!s]%!y[$!wa&7O!sz&g00j?!sy'H!s/-!#Ef&28!t6/9!u/,2g00j]S2:!u|,!t?-28!t:+;!zY&k<S2<O2Q1n!sk$g00lCS2=g00l\S2>!x,$of^O3!#CH+rg00m3S2?f^O1!w`$!s@/n7S2@f^g00nkS2AO2!sH/22!vz$;O1!x;%S2Bg00olS2C!vx%10jS2D!wZ&!|:%12NS2!wm'g013kS2FfTO1!uY/!yJ'!z$$^!z$%4O2!s$,!{:4Q!{:0QQ1SfUfT!{:$Y!#5I&23Q24fVO1Q!x54WQ!wu$!wB0Q!w=/WQ!w&%Q!v}/Q2=Q!vs+a!vs0Q2?fa!vn3Q2@faQ!vd4BQ2CfWO1Q!vI0Q!vD+Q2F!sE$!t[/!v?/a!v?8!uT-X!uTCX!uTDb!uT4b!uT7b!uT:X!uTAX!uT/X!uT1b!uT4!xk4U!xk0UQ1SfYfX!xk$]!xk+!v$$Z!v$C[!v$De!v$4e!v$7e!v$:[!v$A[!v$/[!v$1e!v$6!u:7\!u:Df!u:4f!u:7f!u::\!u:A\!u:/\!u:1f!u:2!x:4Y!x:0YQ1Sf]f\!x:$a!#@J'!uf1^!ufDi!uf4i!uf7i!uf:_!ufA_!uf/_!uf1i!uf4!th1j!th4j!th7j!th:`!thA`!th/`!th1j!th0!wN4]!wN0]Q1Sfaf`!wN$e!wN$!u</l!u<4m!u<7m!u<:c!u<Ac!u</c!u<1m!u<2!tQ-n!tQ7n!tQ:d!tQAd!tQ/d!tQ1n!tQ-!ve4a!ve0aQ1Sfefd!ve$i!{5+!t}$p!t}7q!t}:g!t}Ag!t}/g!t}1q!t}0!t:-r!t::h!t:Ah!t:/h!t:1r!t:+!v74e!v70eQ1Sfifh!v7$m!v7/@ft!tf:k!tfAk!tf/k!tf1u!tf-!sx-l!sxAl!sx/l!sx1v!sx&!u^4i!u^0iQ1Sfmfl!u^$q!#::'!tL$n!tLAo!tL/o!tL1y!tL&g014iS2G!s{$3Q24!yl%6O3S2H!ua'2Q1wfp!#;O+S2I!xv'!#6V0p!#6V3S2JQ!#4o1zO3O1S2K!}10z!{2&S2L!yy0z!x9,S2M!wB-D!vS1lO3S2NO1S2OQ2OO3S2PQ2EQ2NQ2F!uI$!tr/!v#$S2Q!v&&z!v&$S2RO4S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YfIQ2GQ2IQ2XfE!s1$JQ2WfA!s1$KQ2Vf=!s1$LQ2Uf9!s1$MQ2Tf5!s1$PQ2Sg015DS2Z!u<$OO2g015^!u=+!t}'2QQ2Rf0O6O4!s$/!vj$HQ2Y!s^$7F!u{1mO3S2[g018gS2\Q2DQ2[O1fqO2S2]fpf{f0fNO6g01:ES2^Q2[Q2]Q25O3g01;;g01<8S2_f0Q1wQ!sg%!t-0nO3O1frO2!#Mn'0Q11!y6$jO2S2`O1S2aQ1@Q1Ap-0Q1Bf}Q1Nfr!#N2$1=[S2bg01>SS2cO1g01?QS2dg01?jS2ef3ftf!xW$fg01@eS2gf2ftQ22g01BFS2hg01C=S2ig01D5S2jfuO1f0f2O3fuO2i262fdpB0126S2kf0O4O2i271rpB1127!#eO22bQ2cO1Q2dQ2f!yn$!s7%f0g01DiS2lQ2cg01EaS2mf2g01F\S2ng01GZS2of1O1Q1p!ux'<O2O1S2p!s9,22!s9%qQ2qQ1pg01HRS2r!s\%!vK%sO6S2tO2S2uft!sJ%IJS2vO1O4O3O2!u/%!#g/+i283entn10112000021012801i291RpB2129!s+$5g01J@S2w!#ZU%qO1!s0$!wa/f0O2!u{0eQ2!#4:1!{~$x!xz&2xO1fuO2S2y!yK$S2z!ww'{Q2gQ2_Q2z!yQ$y!|r+|ftQ!wQ'!wLE{!wL0Q!wG$Q2mQ2|Q2tO2!vA$Q!v<=S2}!v8/1!v8&:1f!sH$:f0f{fVO6!u}0|f{!u}DpO3S2~!u}'~O1S30ftO2S31!v$%32fs!v$$33!v$&32Q1wQ31!v$'34fs!y'$hQ2iQ2jft!zy+t!u8&6!vEJ33!vE:34!vE%s!vEA!vB5Q2w!v2%O1!y0%|O2!s7,!vK&f0!vDBrO3S35!vD&35O1fvO2S36!vA&7fu!vA%8!vA'7!vA$6!vA+9fu!vA0v!vA+v!vAS8!vA;9!vA%u!vASi2;1o!sE$;f0Q!#wc%fzO6Q2}Q2ZQ13Q2\Q30!#f>$p+01DfsO2S3:ft!uT%;O!#^7$3Q1[Q3:Q31O2Q3;O3!{E$a!{~?!w25tO3S3<!w2'<O1fxO2!w/$fwf0O!y89ufw!um?!#?p3s!#?p/sQ1SfwfvO2O3f{O3f!t{LvO3S3=!t{'=!vV$!t{&y!t{<mf!{4&y!u&9!tH$DQ1FQ!#{M&1O2Q1Ff1Q!#z^$!tcBwO3S3>!tc'>O1!~f%5O3fz!tc>5Q2nQ2of2O1Q2pQ!#8'&Q2rO1Q2sO6O2fz!u$7Q1^Q3>!vn-wQ1Sf{fzO2O3p+01@!#Cc$!uI03!uI%3!uIIzO3S3?!uI'?O1S3@f~O2S3A!uO%}!uO>8!uO&5!uO>}!uO7g01J\Q3?!#v\'p+01Ng01L@S3BQ3@p+01MO2p+01Lg01M]S3CQ3C!sr'pB0000S3DQ3CQ3!#Ca4{O3S3EO1S3F!si$f6O1!zq$000Q3Cp+01K!s4'Af}Q25Q3CQ2mf9!uH&6!uH;S3GO2S3H!sr+f~!s1%g01N=!uF1!u;$!tN$Q3@f~f}f|O8fW!u&$C!wS7|O3S3I!wS'IO1S3Jp+01AO2S3K!#5j%L!xg$!wK,:!u%&7!u%=MO2S3!t]$@!wT,S3O!#Si$!y6&1DQ2eQ!t,&!xc31!t>,;!t>&8!xc=!u&$!t8/PO3S3Q!$/n&!yb/3OO3!v%7}O3S3R!v%'RO1S3Sp+01B!}#&S3T!t4$f1!#lS&S3UQ3Q!sr7~O3S3V!sr'VO1p+01CO2S3W!sr&X!t%$f2!sr'f2f0O1f0n2111000010!#8%$000pB0127!vU+3U!{9%!uB$Q2Z!s?,OO2O2i2<1HpB212<i2=1un0112=010101!sp$5!}W,!u0$3EQ2\Q!zv%@O2S3Y!tr&Zf~f0O3g01O^S3[!y\&!vk-2Q3PO3!s{%g01P8S3\!xL3!vS&!xL=<!xL&9!xLAB!~4/!wF']!xI2P!xI%!v|'1O3S3^!xs&3^!u11!tO+=!tO&:!tOAC!tO5f3!w{$1!w{G]!w{'!$5u$!wg%O4i2>2H!#=I$>!#=O$!w,%g01P!u<$@!w]&f0g01R6f~O1!x@&001!t5&5!sZ+SZQ3N!#J;%U7f9Q3Gg01V]!#3h+O2O3!y%6!sg'XDS3_!#>Z%P!y$+`g01YiS3a!t+$!t[&ZoS3bQ2af9Q2aQ3_Q3`f0O2i2?1l!s|$?g01[MQ3E!sv&O!#85$cQ3Yp+01Jf>f]O6Q1_Q2`f9Q2s!z&$]5!s5$O2O6!s{$c!sG%g01]SQ3HO1g01^Mg01_J!s5$O1O3O2e!sR&3a!s;%2e!u[;Q3BQ!#5;$Mf7O!$$\&3`Q3KO2Q3NO2S3dO3f0Q3[Q13!s%$D!sU&!$9{$?Q13Q3d!|D$Jf0O2O3O2i2@3ms!wV%@!s{'c!v`+eQ1M!#8b$S3fQ2Gp!#8s$Q3f!#BO+!sZ&Q3YO2S3gQ3HO2S3h!}T%!sP$S3iO3fgf6f2O2Q3b!s]&3gQ3GO2!s4$?Q13f0!tj%!uR+!}:$O2Q!ui%!#Cp$jO3i2A1m!u$$AS3k!sv&!t<&eO2S3l!sy+Q1Lf0Q3MO2Q3j!~R&A!sX01LQ3e!tV$O2Q3k!#EE%3iO2!sA$l!sA$g01`C!t-%Q3GO3O6Q3gf:O6Q3hg01agQ3g!zt$O3!#VT$!wt$!#<A+Q3hO3!xI<!sM$!w9%1f0fb!|7;Q1>!sQ$O1f0p+01H!sO<2=g01cRg01dSS3m!#:K&Q3NO4!|u&eoQ3mQ3Zf~Q3Hf~!#3+&f1O7!tv5OIQ1Q!tP$O!#4E&!s2-1Dg01gYS3n!|C$SQ3Yf~O2!tZ$Df0O!td$!$:N,!}[$!{9'Sp+01Nf8!yz%o!#>b$f0O1!v7&M!s8,f1f0O1O5!$$4$O2i2B2nx!tp$BO2!tpAQ3nQ3I!tk$K!{D&!tn@QQ3o!|L%!tC2!t=%Q1^!su$!#EG'|Q1!u@$A!t'&!#EM$E!}G%!tX5V!tX$Wp!#=?%!tX?S!#C>5!t3%3S3pO1S3q!vo$f:O1!#8A$O!u&3!tD'pQ1S!{]$!sX$D!#8o%!tN+1!tN8T!tN:AO3S3r!#>b$Qf;!tK'P!#>Q$!tK'!vG$r!vG,!s`$!vJ&E!tT&!vJ%!$6~$3n!t74BO3S3s!u1&2DQ3s!tC%F!t?%E!u6+3!u68W!u6:DO3S3tO1S3u!u]$f>!u9'Sf5!u9/g01i9Q3t!v['!sU$H!sQ%GO2f5Q3\!t`%L!w/$Cg01j\S3v!tA4EO3S3wQ3m!uC-wO1S3x!uw%2!t$&S3!#NV'g01kTS3zf6!ta$!vv-0!sF'lJS3{Q!t=6FO3S3|!t=1|O1S3}p+01J!t=%IO2!yE$5!|N&3CQ!#gJ%!t/%f3!#?#'3S3~Q1?Q3{f2Q3zf9!ta&3!{|&!|+$1000i2C2st!tw$C!s+$1g01m@Q3wQ3y!ws%Q3Cf7!vW%!~>$O5f1!s@$!u=5GO3S40!u=040!w7%K!u:%JO2!ts'Q3z!$LA$!vI5Q!vD9IO3S41!t,11O1S4!t%$!#Mr&O2S43!vG6!v01<!v0;!v&/Q2G!u`&!tE%43!u3/:!v3$!u4LJO3S44!u414!v;%NO!u8'S45!u1%S46!u4>=!tI'!u5A!sd%3vQ!tF%45!u5/;!u5+f0f2!s3$!#:D5!uJ-46f3f!zA%3!tj?!vx5!zo;4!zo,!sh&3Q3zf>!sh3!sf;5!sf44Q3zf?!v<6!#8'$!sh47!|A-47!sk&6Q3zfA!tS,!tM;9!sc/8!sc&8Q3zfC!tP6S49!#IK%0!sn26!u=45Q3zf@!sk-Q1DQ!tn2!sD+Q49f0Q48Q3b!wu+!xV'!x,+!zN5TO3S4:!zN1:!zN%X!zN%WO2f0f:O5!tF&;Q3zfF!tF&S4;!xu;=Q3zfH!sN+<!#3}6D2H!$X%$Di2E2ev!sF$E!tv7SO3S4=!tv1=!tv%W!tv%V!#3[+f9!t|+:Q3zfE!vD,3b!{'$;!}U:VO3S4>!t51>!t5%Z!t5%Y!t5-!#7+<!wA,!y2,?!|-/I!}r912D!s4$!#6W7UO3S4@!tk1@!tk%Y!tk%X!#6W,4;O5Q!#SU+DQ!tO'Q4<Q!wU/Q3\Q2G!sE,3zfG!w}+AQ4AO3Q2Z!uP3O2Q2Z!st$AO2O4O4!ss$Df;f0f1O7!s4$<!s:&:f0f8!s:'!$Z\$n2001!#Qy$121!#R&,<!#4,,!#FL$0!sX7!#R_$i2F2e0pB212F!t:%!v\%!y^%O4i2G2H!u]%Gi2H2H!sx%H!tR=g01n`!#?v0p!#?T&!zF$Q3u!#?$%f0!vD%!#kB$O!s%$D!#@\2X!x#$f?!sd%T!yI%?Q1Of6!sd$!#@3&xQ1\f0!vu$1W!s/%!wh+4!#4'$!t1;Y!zw$f!xx&U!t1-7!t10}!t1?Q1^Q3|!#=y&+01!$Qa%!t?7[!uO$fB!}5&!t?-9!t?/!#CJ5H!$4X$!tU7!t66\!uT$fC!#4=%f1!t6+:!t6/42Q1\!$LM$Q1W!$LV%3Q1^Q44!#:~%p+01R!uG%!t11^!uF$fE!~A&f3!t1+=!uABL!uA'4!tG'4!tG&3b!vU$!s_;M!s_'5!s_'!s/&O!#n22!wM+p!#4H$i2I1c!wu$I!sA$f!~>$!$d,9p+01a!uY$f!#B[%]f6!$d6+fGQ2GQ!#k#0GO2Q1FfG!#k#&!st2`!sk%G!st%\f5O5fCf1!~Z$!#g7'O4f>!|+&O6i2J4Hnxe!tA$Ji2K3Hc'!s3$K!~dC!zT%!~X=!~R%O6!zv$!#Ia+Q1\!#Ks%Hp!#Ie$S4B!w-&Q!s0%!x'&e!s`'!#LX-DQ4B!#LL$LO3ei2L3H!#Qg%Li2M3Hn!$&0$M!u4HB!u4Ci2N5Hchar!sU$Ni2O2H!vJ%O!sa+1!t/>1!sL7!t/-9i2P3Erm!s3$Pi2Q3Hch!s3$Q!s+/i2R4Hat!#ab$Ri2S2Hp!t-$Si2T4Hro!#ZZ$T!tbCi2U3Hd!v@%U!sSEV3Hs!#`O$V!sSEW3Hnz!s3$W!sSEX3Hf!t$%X!sSEY3Ha!s3%Y!sS'1!sS<Z4Hsv!}9%Z!sT?!#j4$[3Hts!s3$[i2\4Hvis!sa$\i2]4Hat!{q%]!tr=i2^1a!sg$^i2_4HKM!wQ%_i2`3Hf!st%`!zK?!sa%a2HK!sR$ai2b3Hat!s3$b!s_C!#{J3?!#{J/?Q1SfCfBO2O3fG!|>$c2_H!t&$ci2d3HPM!s3$d!|=Ci2e3HP!uR%e!sSEf3Hm!wK%f!u9B<i2g2H!#ne$gi2h3Ht!y/%hi2i4tai!s4%i!$rr+Q1Sf3f2O2f7!uH$j2Hk!sJ$ji2k2H!tE%!s8%!#b|$!#Ly$2i2l6cfg_msi2m9!s0$odeln0112I01!}P%l12!u[%Ii2n1T!s1$ng020!$?^&!$s+/:f9f8O4!$u<A<!#U,$f8!$u<0!t5%!u9$o2H!wN%oi2p2H!tP%pi2q3Hc!uv%qi2r3HK!sL%ri2s2!yr&si2t4path!s4$ti2u3KM!#4Q$ui2v2K!s2%vi2w2!x[&wi2x2!x:&xi2y1A!s1$yo").
Qed.

Lemma open_ret_not_errno : forall fds, ret_in_errnos openat_errnos (alloc_fd fds) = false.
Proof.
  intros fds. pose proof (Open.alloc_fd_le fds) as Hle. unfold ret_in_errnos.
  apply Bool.not_true_iff_false. intros Hx. apply existsb_exists in Hx as (e & Hin & Heq).
  pose proof (openat_errnos_range e Hin) as He. apply bv_eqb_eq in Heq.
  assert (Hu : bv_unsigned (alloc_fd fds) = bv_unsigned (errno_ret e)) by (rewrite Heq; reflexivity).
  unfold errno_ret in Hu. rewrite Z_to_bv_unsigned in Hu. unfold bv_wrap, bv_modulus in Hu.
  change (Z.of_N 64) with 64%Z in Hu.
  replace ((- e) mod 2 ^ 64)%Z with (2 ^ 64 - e)%Z in Hu by (apply Z.mod_unique with (-1)%Z; lia).
  lia.
Qed.

(** openat's refusal test at an abstract input and answer (a closed computation on the table, done once; at the
    walk's concrete input [exact] spent minutes unfolding it, and the kernel more at Qed). *)
Lemma refusal_b_openat : forall i m r, in_sysno i = Z_to_bv 64 56 -> refusal_b i m r = ret_in_errnos openat_errnos r.
Proof. intros i m r H. unfold refusal_b. rewrite H. reflexivity. Qed.

Lemma ast_open_br : forall A Pm PM (Ke : Z -> machine_state -> Prop) KMe (Ko : word -> machine_state -> Prop)
    (KMo : word -> Model -> Prop) path fs ent,
  mat_stable KMe -> (forall fdw, mat_stable (KMo fdw)) -> open_ent path fs = Some ent ->
  (forall ms, Pm ms -> open_at path ms /\ (forall e, 1 <= e <= 4095 -> Ke e (nretA ms (efferr e)))
                       /\ (forall fdw, Ko fdw (nretA ms (eff0 fdw)))) ->
  (forall mo, PM mo -> m_fs mo = fs /\ KMe mo /\ fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None
                       /\ KMo (alloc_fd (m_fds mo)) (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent) mo)) ->
  cps2 segs (AST segtop A Pm PM) (fun c => exists e, In e openat_errnos /\ AST segtop A (Ke e) KMe c)
                                  (fun c => exists fdw, AST segtop A (Ko fdw) (KMo fdw) c).
Proof using Hwx Hsegs.
  ltac2:(KReplay.run1z (kr_t_NodesA ()) [] "#&Zlp%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000PS11g0010S12Q12O2O!s5$NS13p-0i201xpB1120g002US14p-0!s7%Q12Q!sK$pB100!s+&Q!sG'000g003KS15g003nS16g004LS17Q!s%1g0051S18O1O1O1S19!s/%O1S1:O1S1;!t47;!t7/!s;'0Q15Q16Q19O1S1<O1S1=O1S1>g005VS1?g008aS1@g006DS1Af5O1!sr$Af5f0O1O1i213fdw!uX$1g007eS1Bg008?S1CQ1@!v<$9YS1Df4f3O2g00i]S1EQ1@f2O2O3Q13f<f0!sN$;[S1Fg00<6S1Gp,4segsf7f1O3Q1F!v]$Fg00=US1Hg00>1S1IQ18O1f0O2Q1Hf0Q1Ig00>OS1JQ!s%B!v]$S1K!v['!s$02O2S1Lf=f1g00?4S1Mf3g00@PS1Nf!sG&!vc%i221e!ut$2Q1;f:f0Q1Mf2g021^S1O!vC$!sS%12!s]032ms!s<$3Q14!ux%!u[$BQ!w=$AmS1Pf1O1f7!ut$f;f1!sH,!vx'239S1Qg01D5S1Rf1!s:$41S1SQ!s5%O1S1T!w<$;9S1U!s]$O3f9Q1Tg01BFS1Vg01C=S1W!sX&Q1Tf6O3f!t{$!s$%!u%'42mo!u%$4g00B`S1XQ1Xg00D=S1YQ1Yg00E2S1Zp,6segtopfBfAf@f0O5!sD%FLS1[!x6$!x9&l\S1\Q12f0g024hS1]O3S1^Q!sj/EfBf0O1fAf1O5O2pB0122!uI$FfS1_!y='1f6O3S1`!t{'52c'!t{$5Q1YQ1[!zu$;!t$0FfA!t$$@!s+$1O5!t&$1O2Q!sm'!sg'!t4+3g025jS1af6f5O2O3!|_/!s+%f0Q13Q14!u;2DfCg00H?S1bf!zo$O!tg+!v-&Q!uo2HfE!tg$D!uo1!t\-1f9O3S1c!t{1!ud:IfD!su$C!ud5!sg20g00I4S1d!}K$J3!}T&KQfJfIfHQ1b!ut%S1ef4O5g00M6!ta&g00N]S1ffJg00P7S1gQ1e!{i%f5!t]0KfJfIQ1bf7f6!v'%Fg00PmS1h!sK,LQ1gQ1bf8f7O2S1iO1S1j!{v%Kg00RIS1kQ1ffLQ1j!y%$SjS1lQ1i!tA$1Q1FfJQ1j!u5$T]S1mfLQ1i!{<%g00V6S1ng00WYS1oQ1d!vv'4O3g00X6S1p!s9+Q1bf9f8!#4a$af>f=O2O3f0Q!t~/N!t~&:f9O2O!#4f$fNQ!ts%O!sC&;f:O2S1qO1S1rO2Q1lQ1q!u#,MQ1rO1Q1mfOQ1q!tz%Q1FfO!sm&P!sm&<f;O2S1sO1S1t!sm&s!sm,NQ1t!sm%PQ1s!sk%nQ!u]08O3Q!uX,8Q1bf=f<!uX'BfA!uX%fQ!tH&R!tH&!ur$S1uO1!tE&u!tE,Q!sJ&?f>O2S1vO1!tS%SQ1v!u@'!sn'@f?O2S1w!sJ'TQ1w!tu6<!tu0<Q1bfAf@!tu'FfE!tu&T!s}&!u/%!sz&WQ1bfCfB!z@$K!u?&XfCO2fDO2S1xf5!tc$Q!#9g+QQ1x!#9h+LfWf1Q1M!sa&ZfEO2fFO2S1yQ!#8[2!#8V+Tf0!sZ,YfDO2fEO2S1zQ!#8b6!tN1RQ1z!tN/X!tN/[fFO2fGO2S1{!tN>U!tN&y!t>6!w#4A!w#0AQ1b!vt'Q1afKfJ!{P'!tq+TQ1{!tq/[!tq/^fIO2fJO2S1|!tq>X!vA/]fHO2fIO2!t~8!t5'\!t5/_fJO2fKO2!t2>Y!t2&|!s}4!u{4E!u{0EQ1bfJfI!u{'OfN!u{'!tX$^!tX/afLO2fMO2S1}!t[>\!t[&}!t[4fSfLf:!u`&BQ1?Q1PfLO1fY!#3H$]fL!#>:2Q1QQ1R!s>%S!s0&O1S1~O2Q!#=~+[Q1~Q1VQ!#=t$!sS$~fXO3fLO!#=t'!tC0MO1fZ!tC%^fM!tC:M!tC+M!tC$20!tC0\Q20!tC,MO1Q20fYO3fM!tA,!wC2J!wC0JQ1b!w8'Q1afTfS!wC'!tv'OO1f\!tv%afP!tv:P!tv+P!tv%1!tv0_Q21!tv,PO1Q2!s{$fP!v9-fbfQ!t,:Q!t,+Q!t,%2!t,0`Q22!t,,QO1Q22f]O3fQ!u{:N!u{0NQ1bfSfR!u{'XfW!#5>%dfS!t`:T!t`+T!t`%3!t`0cQ23!t`,TO1Q23f`O3fT!xx1!sz0U!sz+U!sz%4!sz0dQ24!sz,UO1Q24faO3fU!uZ8R!uZ0RQ1bfWfV!uZ'\f[!xW-!tU0W!tU+W!#Hp$!tR-g!s@&X!to%5!t^,XO1Q25fdO3fXO!#>2$YTQ1ffnfYO2fZfgfSfBO5!#7#0gfZO3g00[BS26g00[aS27f0g00\9S28Q1=!uK$=fhg00\YS29Q1=g00]9S2:Q1<g00]_S2;O2S2<g00^=S2=Q1=O1O3S2>O3!v9%Bg00^]S2?Q1ffpf[g00_=S2@g00`TS2Ag00a1S2BQ1:g00a[S2Cf\g00c6S2DQ16Q1JQ17!#L8&2EO1S2FQ1IQ1JQ2E!s;%Gg00cYS2Hg00d5Q2FQ2GO2dO3S2I!v/&dXS2J!#4b%1!un$e8S2K!#FY&i261ipB1126O!#:G1hf[O3Q26Q27f0Q!v7/iQ!u]-Q!uX%qf\Q2@Q2AQ!uI$Q2Cf]Q2D!tb%Q2HO3S2L!sY$!t]/Q!tX,!tS%!yi4W!yi0WQ1b!y^'Q1afaf`!#:\3jf]!u-:l!u-6tf_!u-3`Q!txGg00eXfsf^f_flf1f0O6g00gC!sq0_Q!wO%Q2J!tX%fl!su$2g00g_O2f2!u/-mf`!#<d%!|,%;O1S2Mg00hWS2NfaO1Q1EQ1;Q2:Q1:!xy$!#V5'KO1S2OO1S2PO1S2QO1S2RO2S2SO2S2T!s~,;Q2Cfa!w`&!si%!yd%!wj&UO2!t-%g00j?!t,'J!s/-!zO&VO1S2!}d%!vC$S2X!t4,2g00j]S2Y!v%,!tB-2W!t=+Z!ze&k<S2[O2Q2;!sk$g00lCS2\Q1\Q1=Q2<fnO3!#5m'2?g00m3S2]fnO1!w`$!s@/n7S2^fng00nkS2_O2!sH/1;!vz$=O1!x;%S2`g00olS2afaO1g010jS2b!wZ&!|A%12NS2c!s9&g013kS2d!wV$!uT/!yJ%!z$%n!z$%4O!#<v'!#6+5]!{A0]Q1bfbfa!{A'gff!#6++2MQ2NfcO1Q!x:4dQ!wz%!wD/Q!w?/dQ!w+%Q!w#/Q!vz/q!vz0Q2]fq!vu3Q2^fqQ!vk32`Q2afdO1Q!vP0Q!vK+Q2d!sE%!t[-!vF/q!vF8!uT-e!uTCe!uTDr!uT4r!uT7r!uT:e!uTAe!uT/e!uT1r!uT4!xr4a!xr0aQ1bfffe!xr'kfj!#;x,!v/$g!v/Ch!v/Du!v/4u!v/7u!v/:h!v/Ah!v//h!v/1u!v/6!u:7i!u:Dv!u:4v!u:7v!u::i!u:Ai!u:/i!u:1v!u:2!xA4e!xA0eQ1bfjfi!xA'ofn!xA-!um1k!umDy!um4y!um7y!um:l!umAl!um/l!um1y!um4!th1z!th4z!th7z!th:m!thAm!th/m!th1z!th0!wU4i!wU0iQ1bfnfm!wU'sfr!wU&!uC/|!uC4}!uC7}!uC:p!uCAp!uC/p!uC1}!uC2!tQ-~!tQ7~!tQ:q!tQAq!tQ/q!tQ1~!tQ-!vl4m!vl0mQ1bfrfq!vl'wfv!#:R,?Q2]p+01A!u/6p+01B!u2:t!u2At!u2/t!u20!s|&!u5-!t@1C!t@:u!t@Au!t@/u!t@4C!t@+!vM4q!vM0qQ1bfvfu!vM'{fz!vM1!ts$E!ts:x!tsAx!ts/x!ts4F!ts-!s{-y!s{Ay!s{/y!s{4G!s{&!un4u!un0uQ1bfzfy!un&p+01@f~!uq-!tY${!tYA|!tY/|!tY4J!tY&g014iS2e!s~$MQ2N!}q%TO3S2f!uq&!#<8$}!#<8+S2g!sA'!#780}!#783S2hQ!#5Q0p+01KO3O1S2i!}g/!s>%!{a%S2j!zJ3K!xU,S2k!w[-b!vi1xO3S2lO1S2mQ2mO3S2nQ2cQ2lQ2d!uR%!t{-!v3$S2o!v6,K!v6$S2pO4S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wfIQ2eQ2gQ2vfE!s1$hQ2ufA!s1$iQ2tf=!s1$jQ2sf9!s1$kQ2rf5!s1$nQ2qg015DS2x!u?$mO2g015^!u@+!u$+oQ2pf0O6O4!s$/!vv$fQ2w!s^$7F!u~1yO3S2yg018gS2zQ2bQ2yO1f~O2S2{f}p+01Lf0fNO6g01:ES2|Q2yQ2{Q2SO3g01;;g01<8S2}f0Q2CQ!sj%!t10zO3O1!z\$O2!#Nw&10Q11!yH$6O2S2~O1S30!#Wd$p-0Q1Dp+01NQ1P!s^%1!u2$=[S31g01>SS32O1g01?QS33g01?jS34f3p+01Bf0O3S35g01@eS36f2!s<$Q1;!#X0'p+01CO1f0f2O!sZ$CO2i272fdpB0127S37f0O4O2i281rpB1128!#sz0LQ31Q32O1Q33Q35Q1B!s7'f0g01DiS38Q32g01EaS39f2g01F\S3:g01GZS3!#z6$2=!u{&1>O2O1S3<!s9-;!s9%=Q3=Q2=g01HRS3>!s\%!vN%?O6S3@O!uV&!sJ$IJS3AO1O4O3!#dU%8!#uZ+i293entn10112000021012901i2:1RpB212:!s+$6g01J@S3!#an&~O1!s0$!wd2f0O2!u~04Q2|!xi1}O3S3!y''3C!xu%CO2S3D!yW$S3E!wz-FQ36Q2}Q3EQ2CQ3D!}/'3G!uY%!w]'!wXEF!wX0Q!wS$Q39Q3GQ!vP/Q!vK=!vD/1!vD&;1f!sE$;f0!{~%^O6!v43M!s@$!v7D|O3S3H!v7'HO1S3I!td$O2S3J!v:&Kp+01A!v:%L!v:'K!v:$J!v:+!t?$A!{E3B!{E/B!uM&!v]LL!v];M!v]+A!v]SQ3!#b|,!yW%!vN$O2!s=,!vi&f0!v\B~O3S3N!v\'N!ym%DO2S3O!vY&P!z#$!vY%Q!vY'P!vY$O!vY+!~g%!vY3D!vY/D!vYSQ!vY;R!vY+C!z8U<1o!sE$<f0Q1EQ1@!y|&p+01IO6!x'236Q!y,?!wB$!y0?2xQ13Q2zQ3I!#qc$p+01V!sw$O2S3S!s`&O2S3TO2Q1BQ13Q1kQ3SQ3JO2Q3TO3!|y$0!#h2$!uk$!#yR$;g027IS3Ug027hS3V!vg'^!uu%S3WO2S3Xg01M]S3YO2p-!vf$UQ3XQ3YQ32f0Q39f4Q3:Q3;g028DS3ZQ12Q3W!x^%[O1S3\Q3<Q!#6<&Q3>O1Q!#6/$]O2!sf'f3!sK9O2i2=1un2001126!wP'!s'$=!tv$6f0Q3!vM%6f1!tl,14!v}%H!w<0HO1f4p+01T!w<%HO2i2>1s!t/0012>10!t/,1Q14!t/&2!t/-!$9[+!t8%[Q3[!{f%Yf5O1!sy32!sy/!$;P2126f3!u3/!t&3!s}%6!s}5!tx03!$;+1!#97%\!}j0p+01EO3S3^!$+#'p+01^g01L@S3_!~$$^O1S3`p+01]!{B%\f4f4!|='pB0000f4Q!sT%!t+3FO3S3aO1S3bf2!#xy$!wr+2zQ!s~%J!|B&Q2Sf3f2g01N=!t_1!tL$!tJ$!sY'!sW$p!w~$8fUf4!zK-!#4I3p+01GO3S3c!#4L&cO1S3dp!}f%S3eQ2S!xt%K!~{%!$=j$f4f0!#=r$!~w'f0!t3$!|/$3W!t9:IO3S3f!t9'fO1S3gp!~=$2S3h!#5b%ip+01M!t<&7g028dS3j!u9%!|@%kO1S3lf6Q!s0%m!tV2!}V$!#3j'1F!t[:MO3S3n!t['nO1S3op+01RO2S3p!un+Qf0O3Q36f?!sC$!#4Q2S!#4Q&_!sU%S!#4Q'1O4S3q!y}%Q36f>!st$!sf3R!sf'^!sf%R!#59-!u0:NO3S3r!u0'rO1S3s!tJ&!u,+Rf1!#nh&S3tQ3q!sr:OO3S3u!sr'uO1S3vp!~Z$!sr,Sf!$:c'!$;N%0n2111000010!#8K$!|Z$0128!#8'+t!#7F$!#9M&f;Q!x5'g029CS3w!#5]%2!vJ%xO3S3yO1f:Q3y!yt/S3zg029_S3{!$;R3!#:\'!t3&<!t3+Q!t-+3f2O4O3S3|O1f;Q3|!t'/!#;:'f?!#7J$!{@$!#749}!}F%R!tj/~!#;\$0122S40O!#|P7!xi$!#z|&!s3&O1S4!#{&/S42!uF0z!ti,>Q3:Q4!te:O2!yh0QO1Q41p+01]!{$&O2!#=Y0g01O^S43Q12Q40f2Q2eQ!$BA$2Q1]O3!tT@3;f2!v?;!v<%Q!v<-44O3f1Q2x!sw+44O2O4!tW%i2?1HpB212?i2@2He!ve$@!vk%!$A8$!#7q%>!z#$1120126!sF$>!wn%Y!#5/%!#3=4:9S45!#3=,46O1S47f6Q!s0%8!#4m2!#37/!sv&!~[';!}-$!}s3O!}s'[!w0%O!}s'S49!{:$4:!~^,:!to%!si2N!si'Z!si%N!si,;!~a>JO3S4<!}m&4<O1S4=!tP&S4>!}p+N!~d-4?Q4:!su:KO3S4@!su'@O1S4Ap+01P!~d-O!~d-<!~dL4?!~d27Q!w\'g01P8O3S4BO1S4Cf6Q!s0%D!yV/Eg02:XS4F!~XD8!se$Q4C!~:7;Q!}r'N!t+/G!}r,!}o=M!}o/!$4|$4H!}o1I!t]/4E!tF,:!}o$H!}oHMO1Q4Hp+01Y!w8%M!}o/S4!xb$KO!}e$4IQ4Kfd!|g0J!|g$!uG$212?n0112=010101!uY$=f0!#AQ'>!#DT&>!#DT,!vo,!y;$3aQ2zQ3b!y7%2S4L!xz+J!{~%!#<QBHO3S4M!ym'MO1S4!#M\&S4O!st+L!|t'!|1&4;f1O4!zu'PQ36f9!sN$!|K3M!|K'!vO,!|K'Q!|K'!~#'!wn$R!}E&4R!~3-49f2!t='f;!$Lh$!{@GP!{@'f2f1O2!tu-4Qf2O4g02;2S4S!zx=f4Q!zA5!yc0f3Q4JO3O2Q1[f9f9!sA/5!{_&9!u%$8!#Bp2!xB%O2f0!tO>5!zi,<!|1+O!#8}0!tk,!sm<6!sm,=!sm+P!sm7Q1[f;f;!sc/7!#>^&!u>$:!u>;S4T!#Cc%!tL38Q!#<s$!s@$\Q12f1!#:f2f9!tp,@!#R9'S!t6/Q1[f?f?!s[/;!th&?!th$>!th1S4U!w'1!tH$3!tH$S4V!sn/<!tK,C!#<2%4!#<2@V!th/g01ZoS4W!#5G0Q39fD!st&5!stAW!#5i-!}k'[fCfC!tt/!#6G&!$US$B!wN;!{m&43fBfB!#7,3Q39fE!td&6!tdAX!#7O2!$Zc'!tH8!#C_55f!sF$S4X!#5_-!sr%AQ4XO1f@!s,$!st-2O4f=f0O!#?+$?!s+$@!#?R'!~S%00121!~S-!sL%2!sL7!~|%!sL%f!$`-,!#9;2N!#9;-N!#9;$Y!#9;-!~u1!#:W-:Q4Y!#97GNO1Q4Yp!#?3/!}:1!tl;O!tl/O!tl%Z!tl;!#3:0:Q4Z!tlHOO1Q4Zp!#Ad/!}60!~>$!#G&/f8!t9,?Q3:!tr,R!tr%[!tHHRO1Q4[p!#M{/!tH1!|i6@!t>0S!t>%\!t>HSO1Q4\p!#O{/!}89!#3v11Q!#3Z-!|w,>f>!|w8A!tr0!$IF$4]!trHTO1Q4]p+01`!tr%T!tr1!|R$>!}F$=!}F:4B!}+5=!#CJ%^f<!s0&_!}229!}2,i2A2_H!s2$A!}8C!#@J$!#='%002!s/$!s'$i2B2HrpB212B!#A0$!sX$B!v]%!#XN,g01PXS4`p+01K!#Wh$O2f0Q3Xg01R6f5!#VN$4aO!#Af$2f!#K$+!s\%MQ48O!$hW$;Lp!#?x$!vo'LO1f8p+01XO3O2!#B[%001!u7&!#B[4!#]-2!tw0SZS4b!$pN&!tr'U7S4cf9Q3]g01V]S4dQ3\Q3<O2!wZ&!u$0bQ47!sb$!sZ%:f8!#R494eQ4d!sD$O2O3!u0-!#DeI!u01XDS4f!#e[%!w1%O2S4gg01YiS4h!uJ'!w@&!}1$0f9Q30Q!s]+bp!#DR&if0O2i2C1l!t9$Cg01[MQ4M!sO&a!w?%2S4jQ4Op+01Zf>f]O6Q1oQ2~f9Q3?O3g01]5!s5$O2O6S4kQ4fQ4j!sJ%g01]SS4lQ3mO1g01^MS4mg01_JS4n!s;$O1O3O2e!s[&4h!s;%2e!w85fQ4iQ4h!w>$!uV$!t91Q4lQ4DO1Q4mQ4n!s1$!t&4!s;$2e!wK`Q3_Q3df3!#:,$MQ1kQ4gQ3eO!#`K%!$&Q%!#`=/_Q3gQ4a!sU'iQ3hO2S4oQ3lO!$]j+^Q43Q1!s%%Fp+01cQ!#iB&Q3xO3S4p!$ve$!#k%$M!#kU+!s'$QO2S4qQ3pO!#VM-Q4p!#>f:S4r!$&V$zQ3of0O2!#V3$D3ms!|d%D!t30ep!#Qi$S4s!t=+t!$_S'S4uQ2!sI$b!u+-!#?1&1f0O4S4vO3S4wQ4u!u<24s!#~i5!z<%3S4xO1S4y!tB+zO2S4{!#G3%!uY%w!uY=|O2O2S4}Q2zQ4y!tI$S4~O3ftf1g02=4!$ri%2Q4W!t_&4{Q4|O2!s4$BQ13!#gY%o!t{'qp!#;'%1Nf2!$a{$S50O3i2E1m!vW$ES51!sv&!tE&tO2S5!sy,Q1Mf0Q4rO2Q50!#3e%E!sX01MQ4t!tV$O2Q51!#q=%4~O2Q1MQ52!sA$g01`CS53!t1%Q4|O3O6Q4{f>O6Q4}g01agS54Q4{f=!sD&O4O4Q3_Q4yf8!#Cz+!w`$55!{8%4{f:Q55!{1%S56eQ56!#\&>0!#\&>_Q3gf5Q46!t&&oQ47!{Z&!{T2]f9!{E14o!#U:&f9!xM:57!{$+g!{$'!zy04j!#5D&58Q1Of8!zj$59!zj&\f8Q59!zL3jQ4OO2S5:Q39f9Q4e!xQ%;!wa$N!sW$S5<O3fof8O1!yO,5:!sR$!yO3g!~V+p!#Dd%1Of9!yO'=!xm'S5>!xp-NQ58O2S5?!yJ257O2Q!s[,!sX01MQ58!t}&Q5>!yJ&5<!yJ&?!tl%53!t+%Q4e!yE$5:f:O6Q5;Q54Q5:!ug%!y@/Nf4!#[C$!uY&D!y-%@eQ5@!#6J`f2f0!#>i/fg!#8F2f4Q46!#>W%fb!#>7_Q1A!#rj%!#>2$p+01W!t>3Q1A!tA$!sL%p+01Vf8O1!tGWg02>_Q3aQ4LQ2Sp+01J!#r8%4S!xA$2!$[f&J!$Z\&JQ2VO1S5A!$ZP$S5BO1S5CO1S5DQ2RO3S5E!sd1JQ!sJ%FO1S5G!sJ&H!t04!$[`&5AO1S5IO1S5JO1S5KO1S5LO1S5M!sb&N!tl95I!t_%OO1S5PO1S5Q!sW&R!sW62QO1S5SO1S5TO1S5U!sR&Vg02@GS5WO2S5XO2S5YO2S5ZO2S5[O2g02@dS5\Q!$>W&!#8R$!$>Z%5]!#Mw&;Q2C!sA$!$SoA!sJ&!$No@p!#]x$O!$Jk/!s;%!$G:8Y!$D'63dQ3dO3Q2cQ3cQ2d!u0+!tY1!$AH1Y!$YR65WQ!ua5M!uaFM!uaGZ!ua7Z!ua:Z!ua74NQ4N!ua%4M!ua&M!ua2M!ua4Z!ua8\!u[0N!$Cu,5^!u^<N!u^G[!u^7[!u^:[!xA8gQ3g!xA&f!u^&N!u^2N!u^4[!$Y645WQ!uD>O!uDG\!uD7\!uD:\!w|8=Q4=!w|&<!uD&O!uD2O!uD4\!uD6\!u>9P!$HV45_!uA6]!uA7]!uA:]!uA8AQ4A!uA&@!uA&P!uA2P!uA4]!$Xl25WQ!to8^!to7^!to:^!to8yQ4y!to&x!to&Q!to2Q!to4^!to4\!ti3_O3O1S5`!tl3_!tl:_!{>8oQ3o!{>&n!tl&R!tl2R!tl4_!$XD05WQ!tU5`!tU:`!tU8sQ3s!tU&r!tU&S!tU2S!tU4`!tU2\!tO0a!tO&S5a!tR3a!tR8vQ3v!tR&u!tR&T!tR2T!tR4a!$We-5WQ!t;5b!$Uv7!#LN4PO3S5bO1S5cQ5c!tW%5b!tW&U!tW2U!tW4b!tW0\!tQ0c!$Qr,5d!tT@QO3S5eO1S5fQ5f!tT&e!tT&V!tT2V!tT4c!$W]+5WQ!t:BRO3S5gO1S5hQ5h!t:&g!t:&W!t:2W!t:4d!t:-\!t4=SO3S5iO1S5jQ5jO3S5k!t7$i!t7&X!t72X!t74e!$Y,&5WQ!sc%!t23TO3!st&Y!st2Y!st4f!$XH'2AAS5lQ5EQ5[!t&$EfDf@O1Q32fDfAO1Q14fDfBO1!$=54^O1p-0fEfD!sM$!sD2_!sD$g02A]S5mg02B:S5nQ!s%-f0Q5B!s'$i2F1pn0112F0003!#w2%!s#$i2G1tpB012GQ5CQ2QQ5mQ12Q5nQ!#tM$!sn%C!s'$i2H1z!sn$H0003!sk&1!#b7'GQ5DQ2Rf6O6O6Q1B!tV$BQ2PO3Q3!s4'!tj$p-0f0g02B_S5o!v7$W!tn9!#I#$S5pQ2HQ2Pf0O6Q5Wg02C;S5qQ5Wf0O2S5ri2I2H9pB212Ii2J3Heq!s3$JQ5Wei2K2X!#}`$Ki2L2X0!s2$Li2M2X1!s2$M!s8'N1X!s1$Ni2O2H8!s2$Oi2P2H!#RM$P!x8$lQ5HQ5Z!u0$HfE!x8$32fE!x8%4fEfC!xA7!w{%fFfE!xA7`!sD$!wG9F!s'$!wBAG!wB&!w@'FQ2Q!w@,FQ!vc&Q!vc&Q5!#fg$I!vG,!vA%!v%%!v5/!v0%!s+$P!t<$O!us$lQ5NQ5Y!sr$NfF!us$32fF!us%4fF!zy%3!u^8fGfF!u|7a!u|+!{53f0Q18Q18!y@>G!%%F&Q5A!si;!sG&!s-&!ssAKQ5I!sn7Q1K!s'$!sd@2OQ5J!sd82O!s'$!sdAPQ5K!sd9P!s'$!sd?S5s!~&$L!yd82Q!s'$!yd?S5tQ2RQ5Mg02CZS5u!sc$M!yx%4O6!s$,!z+&18Q2V!z++18!t|%!$T@$!~>$Q5o!~A?!zY$V!zY`O!}W'Y!zY$RQ5X!sr$RfG!zP$32fG!#6K%fG!}9%3!z;8fHfG!zY7b!zY<Q5O!s'$!x@@5P!#6^;P!s'$!~=AQ!#6Y3O!#6Y/OQ!#5|1!~?bX!vd$V!x+'VfH!v[$32fH!#4n%fH!}y%3!vF8fIfH!vd7c!vd3!zi%T!v8,!z:&UQ!z5&U!z5-!ur&2PQ5S!ur+2P!z,3o!#9HAQ2HQ5S!z,iW!v8sqQ5Wf6!$92%!tSH!#xV'O!s0+!s:9>O6i2Q2H7!s6$Qi2R2H!%\G$Rf0!%\Q%Pi2S2H4!s2$S!s<+Ri2T2H!#bg$T!s<+Si2U2H!#e\$U!s<+Ti2V2H!w1%V!s<+Ui2W2H!#an$W!s<+V!s+$?f=!s6&!$~6'2!#BD&SO2g02D6O3O1d!u@&6OIQ1[f4Q1Y!v`&!s1,Q1Fg01gYS5vQ3aQ1bQ4Lp!$To$f5f5!#|2&!$Uj%0O5!%^$0p+01`f6!#d;&!#c6$S5w!tF%f0O1!#b6$f1!sA$5!$W]$O2i2X2nx!sL$XO2Q1[f5!tl,5!tl/Q5vQ3cQ1bQ3ep!#w|$f6f6!tg66!tg3aQ5w!#t<$!tM3!tG%Q1n!t%$p!$VS-Q!#xT$L!t:&O!$xA&Qp!#rB$O3f0f7!tp4f!tp$hp!#jq$f8f8!tp68!tp3c!vW$=f6!#fg%5!t{7!t1&4<!wd$>p!#jH$f9f9!t121O5f9!t13d!t1$Af7!t1&!w[-!t1'Q1nQ4@!u~1K!u~&Pp!$/W$!u~+Up!$':$O3f0!te$x!te$z!v=&f;f;!te23O5f<!te3gQ3_Q3s!$;|$O!$>J&5!te/f=Q1XQ1Y!sa3jf=f2O1f<!s+$0O!%i9-1f!%i,-125S5xg01n`!sh=Q5ff8!s5$3f2O1O7Q1[!tD$YQ1F!tJ3kf>f3O1f=!s+$!tJ$BQ1Yf9f3O1Q1bQ2zQ5hQ1l!uM%Q1g!s/%!#q4'5!{T$!t-<lf?f4O1f>!s+$!t-,:f4!t-,j!t-?Q1nQ5i!sW%f3!#|0$!t87nfAf6O1f@!s+$!t8,<f6!t8+!#PM5UO3S5yO1!tQ9!t66ofBf7O1fA!s+$1!t6+=f7!t6?V!#\X$l!#|1$Q1g!%KR%3!%'32p+01WO3S5zf>f8!%sY$f0!tT221fDf9O1fC!s+$3!tT+@f:!tT?!#is%lf4!tT'4!tT&4W!vu$!s_;!#gq%lf5!s_'!s/&Y!u67[O3f0f;O3i2Y1c!x6$Yf9f5f1!sr$!tX%4fAf;!wq$6i2Z4Hnx!#yp$Zi2[3Hc'!s3$[!#yw,!#=Y$!$>O65!sL7!$>O&2122i2\3Hki!sS$\i2]2T!s2%]!#7~%!}P$5x!z&$e!|L&1!}/0]!}z&0!$A44g02EYS5{Q3{!wL$2Q5{Q5{O3S5|!#p?'g02FNS5}!s?&~!s?/GCS60!s?$!s</H8S61!s<%5W!#^B%2x!t,%O2S62O3O4O3S63!vn$!#3_5if<Q63O1f;!s,%0O5p+01Sf1Q!$\b$!$I:+!~t2p+01hf0!$m7$gf2!%u%+Q5{!$]<'Q5{!$IU%!#5#1!s\$Q5{!sf%f!|4$3{Q5|!s^,29!s/$}!s/&60!s/'!%$m$2O1O3O3S64O3O3Q62O3f0O4!$ss$012[!#4'%!|M$3uf!$Ek5Q!wX%!wJ%5~!uc$0!t$$!#BX$12Ci2^1a!s1$^!sE-!s-%!#D}'!wY'f!#4,$4f3!$+t$i2_1bi2`2l'!$vy$C0002002012_12`!tp$C!s+$^i2a2Inp?100112aQ5{Q6!#`Y$!x5,5!$qE%O3f1Q4B!xC;jQ4^Q4_!x;3!%y82p+01l!x+%!x5&f!#;o$!%yA&fB!$wb&!vm35bQ4!#]s$O3g02HmS66!{}$Q!tr'[f1O4!s/$!$?:'1S67Q66Q5gf9Q4B!sN-Q67g02JWQ5i!#8?'p+01X!$M%%O2S68g02L:S69fBfBg02MXS6:!t&'!#}l,X!#YA%p+01^!$sc8S6;!uK&6O2S6<!#=}%!#pT%2S6=g02O7Q5iQ68fBfB!#=t1:fBQ6;!sg%Q4Bf6fB!tO-nQ5y!&+-%!td4`!ti$!td;>!$8:31nQ5zf>Q3k!vL%a!$8,+f;Q5!xM$d!xp524fGQ3yO1fF!s,%!xx&^!~5C26p+023!x~&22!~5/f3Q2eQ4V!sY35!sP%!%6G$21f1O5f2!}@9!s-$!$2UT!u|'46!u|%`O3f0f5!$&dE1!$&d0O9Q10!yG%2eQ69fCfCQ!y\-6>!y-'f0O3S6?Q4S!wx$f1!tH%^!#=%$!#G-%!sC%^!|L']!#>S$S6@Q69fDfDQ!z_?!z1$`!xy;A!tW+!#9Z'Q6?Q1[!s~36Af2!$I\+!t_$`f2!t_%_!$9G$f0fF!tN,!tb?dp+01c!tb9f5O3!t/&df!wO&cf6!v,,!zy%!t,,!sP'3Q3{p+01ef7!s;'7O1g02PZS6B!sW2ef7!$LQ$ff8!%`?&!sc+!sR2ff8!v:'g02Q5S6C!sQ%9!#AG$O4O3i2b2H!#=_$b!z6&!yn,!tz37O3S6D!u[&!tO%!sv$8!u[0!s\1c!uX$4F!uX5Q6BQ6D!sh+!uB,d!uB6e!uB,Q!u=%df8!u=,!u7%!$3=J!$5t'0!#A'>012?Q6@!{I8Q69fEfE!yC@bp+01a!yC9!z|+2O3!#5P%f2O1Q43fFfF!s}@c!t&$!zB:!$R/'S6EQ63g02R[S6F!vk2af3!y[%bf4!w?/af3!w?4b!sz%!w?-af5!#Jc$O4O4i2c2H!#og$c!~F'_!uA+Q6EQ4BQ!tO4`!tO'a!tO1`!tO6a!tO4`f4!tO,!tI,!x4-!$SX,!x6%O4Q33Q6?!#:h%!$%c$f0O3O2ei2d2tr!sN$dg02S6Q6<Q6=O2eO6i2e2N!#\6$ei2f2N!#oT$fi2g2R!s>%gi2h2R!s>%hi2i5Hlift!s5$iQ1nQ3r!#=I%3sQ1l!#SI%!yi$RO2S6G!#J'%Q!s0'!to$!$;t$O2S6HO3e!sm'!#T;-NQ6GO3Q!sF$i2j3H!#Y1%ji2k3Hn!%G5$k!#IqGX!#IqDl2K!#^z$li2m1!#_9$mi2n3mdl!s3$ni2o3eff!s3$oi2p1!#aC$p!s+$!v<%:i2q3Erm!s3$qi2r3Hch!s3$r!s+/i2s4Hat!v|%si2t2Hp!tv$ti2u4Hro!$Il$u!$Y\Bi2v3Hd!v#%v!sSEw3Hs!$TH$w!sSEx3Hnz!s3$x!sSEy3Hf!t$%y!sSEz3Ha!s3%z!sS'1!sS<{4Hsv!#P'${!sT?!%#{$|3Hts!s3$|i2}4Hvis!sa$}i2~4Hat!#P=$~!tr?212^i305HKM!wM%30i315Hfree!s5$1!z0Ci325HKMe!sd%2!sUE33Hf!tv$33!sS?!th%43HKo!sS$4i353HK!td%5!t5E63Hat!sS$6!uwC!%Zz3?O!%Zz-?Q1bfDfC!#^_%fIfHO2O3!#TH$Ai373HPM!t8$7!teE83HP!vI%8!sSE93Hm!x|$39!vIB?i3:2HHpB213:i3;3Ht!z`$3;i3<4tai!s4%<!#_,+Q1b!&QG$Q1a!&C^&ei3=3Hk2!sR$=i3>3Hk1!s3$>i3?2H!tZ%!#3k$!#7O$!x1&i3@6cfg_msi3A9!s0$odeln0112Y!%/D%3@13A!s[$Yi3B2T!t4%Bi3C2T!t3%Cg02TS!tn+!#HD+f>f=f<O4!&JNA@!$g4$f<!&JN0!tB%!&J5;@!$x&-!&J5-!s^%O4ei3D2H!xP%Di3E2H!x/%Ei3F3Hc!vx%Fi3G4HKM!zk%Gi3H4HKM!zl%!$gl$9i3I2!{`&Ii3J4path!s4$Ji3K3!sa'Ki3L2!{Z&Li3M3!sl'Mi3N2!{f&Ni3O2!z3&Oi3P2!yj&Pi3Q1!w'$3Qo").
Qed.

End Rules.
