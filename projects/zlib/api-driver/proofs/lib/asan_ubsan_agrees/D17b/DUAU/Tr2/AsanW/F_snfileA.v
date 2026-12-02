(*                      (                      phase 2,                    /       ; api r2         , ASan+UBSan pin         ,
   lps         ): D17b/DUAU/Tr2/AsanW/F_snfileA.v =               r10 (                         , TOOLS         ; its output is byte-identical to
   r9's) of the placed DUA r2 text                                (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA -> AddrAU,
   DAImg -> DAUImg; REVIEW lines 2: REVIEW-HEX 0xffffffff x2, 32-bit mask values, kept. The walks are kernel-checked against the AU image. The ASan headers follow. *)
(*                         (claim              , phase 3 VSN; RULING     names kept): r2 port of the 11-15        
   D17b/AsanW/F_snfileA.v (replay-free) to D17b/DUA/Tr2/AsanW/F_snfileA.v = relabel_a1 + repath_a1 (5 symbol +
   offset relabels); declines_a1 finds no decimal image literal left. *)
(* reloc14 f2dd2bb29a36c499f55e3f4e2b3b74bf *)
(* mmap-port ((d), printf on ASan): DU/Pf/F_snfile on the s16 ASan image in the footprint form: the 232-byte FILE musl's
   vsnprintf builds, __towrite on it, and the memory sink of AsanW/F_printf_iface3's Section Sink3 that vsnprintf's output
   goes to. The ASan layout differs from DU's in one frame: vsnprintf calls vfprintf through ASan's interceptor (frame
   48), so musl vfprintf's frame (368) lies 48 bytes lower and its lent 80-byte buffer is at Fp - 400; the sink pins the
   320 bytes between the buffer and the FILE (the top of vfprintf's frame and the interceptor's frame) as DU pins
   vfprintf's 272. The destination lies outside the buffer span on either side (DU had it above: in the ASan image the
   callers' line buffers live in fake frames). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit Stdio_kit2 F_syscalls StdioFiles MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_iface F_pop_argL F_printf_iface3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_sn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Notation z64 := (Z_to_bv 64 0) (only parsing).

(** entry points of this image (s16) *)
Definition SN_WRITE : Z := AddrAU.f_sn_write.
Definition VSNPRINTF : Z := AddrAU.f_vsnprintf.
Definition VFPRINTF : Z := AddrAU.f_vfprintf.
Definition FWRITEX : Z := AddrAU.f___fwritex.
Definition TOWRITE : Z := AddrAU.f___towrite.

(** the frames between the FILE (vsnprintf's sp) and the lent buffer *)
Definition VF_FRAME : Z := 368.         (* musl vfprintf *)
Definition IVF_FRAME : Z := 48.         (* ___interceptor_vfprintf *)
Definition SNB_OFF : Z := 400.          (* internal_buf = Fp - 400 (vfprintf's sp + 16) *)
Definition SNSPAN : Z := 648.           (* the buffer span [Fp-400, Fp+248): lent buffer .. cookie *)
Definition VFREST : Z := 320.           (* the pinned bytes [Fp-320, Fp) *)

(** the FILE (musl struct _IO_FILE, DU/Pf/F_snfile's cells) *)
Definition snfile_cells (flags : word) (wend wpos wbase buf bufsize : Z) (mode : word) (CK : Z) : list cell :=
  [C4 flags; C4 z64; C8 z64; C8 z64; C8 z64;
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 z64; C8 (Z_to_bv 64 wbase); C8 z64;
   C8 (Z_to_bv 64 SN_WRITE); C8 z64; C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 z64; C8 z64; C4 z64; C4 z64; C8 z64; C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 0xffffffff); C4 z64;
   C8 (Z_to_bv 64 CK); C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64].

Section CANSEC1. Context {rc : runConstT}.

Lemma snfile_cells_size : forall flags wend wpos wbase buf bufsize mode CK,
  Z.of_nat (cells_size (snfile_cells flags wend wpos wbase buf bufsize mode CK)) = 232.
Proof. intros. reflexivity. Qed.

Lemma snfile_cells_flags_byte : forall m A flags wend wpos wbase buf bufsize mode CK,
  rw_cells asegs m A (snfile_cells flags wend wpos wbase buf bufsize mode CK) ->
  rw_cells asegs m A [CB 1 [Z_to_bv 8 (bv_unsigned flags)]].
Proof.
  intros until CK. intros FC. unfold snfile_cells in FC.
  apply (proj1 (rw_cells_app asegs m A [_] _)) in FC. destruct FC as [F0 _].
  pose proof (rw_cells_recast3 m A _ [CB 1 [Z_to_bv 8 (bv_unsigned flags)]; CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned flags) 8))] F0
                ltac:(cbn; repeat split) ltac:(reflexivity)) as F1.
  apply (proj1 (rw_cells_app asegs m A [_] _)) in F1. exact (proj1 F1).
Qed.

Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac if_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.

(** __towrite on this FILE (leaf; AsanW/F_vfprintf.towrite_proof over snfile_cells) *)
Lemma towrite_sn : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (flags mode : word) (wend wpos wbase buf bufsize CK : Z),
  rw_cells asegs m (bv_unsigned a0) (snfile_cells flags wend wpos wbase buf bufsize mode CK) ->
  Z.land (bv_unsigned flags) 8 = 0 ->
  (0 <= buf) -> (buf + bufsize < 2^64) -> (0 <= bufsize) ->
  mem_inv asegs m ->
  rng RNG (bv_unsigned a0) 232 ->
  evtF asegs RNG (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (mode' : word) (m' : word -> option byte),
               ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (ret_pc ra) fc None m' (seg_rom asegs)
               /\ munch [(bv_unsigned a0, bv_unsigned a0 + 232)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
               /\ rw_cells asegs m' (bv_unsigned a0) (snfile_cells flags (buf + bufsize) buf buf buf bufsize mode' CK))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 TOWRITE) fc None m (seg_rom asegs)).
Proof.
  intros until CK. intros FC NOWR B0 BHI BS0 MI RFP. unfold TOWRITE.
  pose proof (rw_cells_bound _ _ _ _ FC) as FB. cbn [cells_size snfile_cells csize Nat.add] in FB.
  set (Fp := bv_unsigned a0) in *.
  replace a0 with (Z_to_bv 64 Fp) by (unfold Fp; rewrite Z_to_bv_bv_unsigned; reflexivity).
  pose proof (munch_refl [(Fp, Fp + 232)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold snfile_cells in FC.
  assert (FL8 : Z.land (bv_unsigned (zx32 flags)) 8 = 0%Z).
  { unfold zx32. rewrite unsigned_lit by (pose proof (Z.mod_pos_bound (bv_unsigned flags) (2^32) ltac:(lia)); lia).
    rewrite <- Z.land_ones by lia.
    rewrite <- Z.land_assoc. change (Z.land (Z.ones 32) 8) with 8%Z. exact NOWR. }
  do 5 zs. rewrite FL8. zs. zs. if_lit.
  do 10 zs.
  apply evtF_done. repeat (lazymatch goal with |- ex _ => eexists end).
  split; [cbv delta [mkR]; reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  unfold snfile_cells. match goal with H : rw_cells _ _ Fp _ |- _ => first [exact H | let t := type of H in idtac "FC:" t; fail] end.
Qed.

(** the memory sink *)
Section SnSink.
  (** [Fp]: the FILE (= vsnprintf's sp); [D]: the destination; [n0]: its capacity in characters (vsnprintf's n - 1:
      the NUL always fits); [vfrest]: the VFREST bytes between the lent buffer and the FILE; [modew]: the FILE's mode
      word after __towrite *)
  Variables (Fp D n0 : Z) (vfrest : list cell) (modew : word).
  Definition SNB : Z := Fp - SNB_OFF.        (* the lent 80-byte buffer *)
  Definition SNCK : Z := Fp + 232.           (* the cookie {s, n} *)

  Definition SINK_sn (m : word -> option byte) (o : list Z) : Prop :=
    exists (flushed buffered : list Z) (junkB junkD : list byte),
      o = flushed ++ buffered
      /\ Forall (fun c => 0 <= c < 256) o
      /\ zlength buffered <= 80
      /\ rw_cells asegs m Fp (snfile_cells (Z_to_bv 64 0) (SNB + 80) (SNB + zlength buffered) SNB SNB 80 modew SNCK)
      /\ rw_cells asegs m SNB [CB (length buffered) (zb buffered); CB (80 - length buffered) junkB]
      /\ (let k := Z.min (zlength flushed) n0 in
          rw_cells asegs m SNCK [C8 (Z_to_bv 64 (D + k)); C8 (Z_to_bv 64 (n0 - k))]
          /\ rw_cells asegs m D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) flushed)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) junkD])
      /\ rw_cells asegs m (Fp - VFREST) vfrest /\ Z.of_nat (cells_size vfrest) = VFREST
      /\ 0 <= n0 /\ GLOBALS_TOP <= D /\ D + n0 + 1 <= 2^47 /\ GLOBALS_TOP + SNB_OFF <= Fp /\ Fp + 248 <= 2^47
      /\ (Fp + 248 <= D \/ D + n0 + 1 <= SNB).   (* the destination above the image (apart from ASan's runtime
                                                    cells and the stack guard) and outside the buffer span *)

  Definition SN_B : Z := Fp - SNB_OFF.
  Definition SN_BS : Z := SNSPAN.
  Definition SN_DS : Z := n0 + 1.

  Lemma sn_sink_frame : sink_frame_stmt3 Fp SN_B SN_BS D SN_DS SINK_sn.
  Proof.
    unfold sink_frame_stmt3, SN_B, SN_BS, SN_DS, SNSPAN, SNB_OFF. intros W m m' o HS MU WM D1 D2 D3.
    destruct HS as (flushed & buffered & junkB & junkD & Eo & RNGo & LB & FC & BUF & CKD & VF & VFL & Hn0 & HD & HDhi & HFp & HFhi & SEP).
    cbv zeta in CKD. destruct CKD as [CKC DST].
    remember (Z.min (zlength flushed) n0) as k eqn:Ek.
    assert (Hk : 0 <= k <= n0) by (unfold zlength in Ek; destruct (Z.min_spec (Z.of_nat (length flushed)) n0) as [[? E]|[? E]]; rewrite E in Ek; lia).
    pose proof (rw_cells_bound _ _ _ _ DST) as BD. cbn [cells_size csize Nat.add] in BD.
    pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB.
    unfold zlength in *.
    exists flushed, buffered, junkB, junkD. unfold zlength.
    split; [exact Eo|]. split; [exact RNGo|]. split; [exact LB|].
    unfold SNB, SNCK, SNB_OFF, VFREST in *.
    split. { eapply rw_cells_transport; [exact FC | exact MU | exact WM |].
             eapply Forall_disjoint_from; [exact D1 | lia | cbn [cells_size snfile_cells csize Nat.add]; lia | cbn [cells_size snfile_cells csize Nat.add]; lia]. }
    split. { eapply rw_cells_transport; [exact BUF | exact MU | exact WM |].
             eapply Forall_disjoint_from; [exact D2 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia]. }
    split. { cbv zeta. rewrite <- Ek. split.
             - eapply rw_cells_transport; [exact CKC | exact MU | exact WM |].
               eapply Forall_disjoint_from; [exact D2 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia].
             - eapply rw_cells_transport; [exact DST | exact MU | exact WM |].
               eapply Forall_disjoint_from; [exact D3 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia]. }
    split. { eapply rw_cells_transport; [exact VF | exact MU | exact WM |].
             eapply Forall_disjoint_from; [exact D2 | lia | lia | lia]. }
    repeat (split; [first [exact VFL | lia]|]). lia.
  Qed.

  Lemma sn_sink_flags : sink_flags_stmt Fp SINK_sn.
  Proof.
    unfold sink_flags_stmt. intros m o (flushed & buffered & junkB & junkD & _ & _ & _ & FC & _).
    exists (Z_to_bv 8 0). split; [|reflexivity].
    pose proof (snfile_cells_flags_byte _ _ _ _ _ _ _ _ _ _ FC) as F1. rewrite unsigned_lit in F1 by lia. exact F1.
  Qed.

  (** the caller's sp: out() is reached from printf_core under vfprintf under its interceptor under vsnprintf *)
  Definition TOPOK_sn (sp : Z) : Prop := sp + VF_FRAME + IVF_FRAME <= Fp.
  Lemma sn_topok : topok_stmt TOPOK_sn.
  Proof. unfold topok_stmt, TOPOK_sn. intros. lia. Qed.
End SnSink.

End CANSEC1.
