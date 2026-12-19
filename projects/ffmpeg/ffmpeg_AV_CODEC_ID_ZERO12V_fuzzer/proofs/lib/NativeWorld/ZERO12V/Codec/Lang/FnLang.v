(* Experiment 7 (harness-structures): the function-contract language of VNULL's NativeWorld.FnPc (FnBase, FnForm,
   FnForm2), restricted to the definitions a contract STATEMENT needs.  Every definition below is copied verbatim
   (text-identical) from ffmpeg-vnull/theories/Contracts/Language/{FnBase,FnForm,FnForm2}.v, so a statement written
   here means the same as the same statement over NativeWorld.FnPc.FnForm2 (exp1/exp3).  Only the imports differ. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From LinuxProcessSemantics.Common Require Import FPSteps Hoare.
Import ListNotations.
Open Scope Z_scope.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Definition fp_kept (fx fx' : FPState) : Prop :=
  frm_zero (@fp_csr fx') /\ forall r, reg_get (@fp_regs fx') r = reg_get (@fp_regs fx) r.

Definition fn_ret {fx : FPState} (ra : word) (regs' : bvmap 5 word) (mem' : word -> option byte) (md' : Model) : config :=
  mkCfg (mkst regs' ra mem' (seg_rom zsegs)) md'.

Record fstate := FS { s_fx : FPState; s_L : layout; s_A : astate; s_regs : bvmap 5 word;
                      s_mem : word -> option byte; s_md : Model }.

Definition f_at (pcw : word) (s : fstate) : config :=
  mkCfg (@mkst (s_fx s) (s_regs s) pcw (s_mem s) (seg_rom zsegs)) (s_md s).

Definition f_entry (pc : Z) (s : fstate) : config := f_at (Z_to_bv 64 pc) s.

Record fcontract (Args : Type) := FC {
  fc_pre : fstate -> Args -> Prop;
  fc_ret : fstate -> Args -> fstate -> Prop;
  fc_exit : fstate -> Args -> fstate -> Z -> Prop }.
Arguments FC {Args}. Arguments fc_pre {Args}. Arguments fc_ret {Args}. Arguments fc_exit {Args}.

Definition fc_out {Args} (C : fcontract Args) (s : fstate) (a : Args) (c' : config) : Prop :=
  exists s', (c' = f_at (getr (s_regs s) 1) s' /\ fc_ret C s a s') \/ (exists xpc, c' = f_entry xpc s' /\ fc_exit C s a s' xpc).

Definition fc_holds {Args} (C : fcontract Args) (pc : Z) : Prop :=
  forall s a, fc_pre C s a -> SR zsegs (f_entry pc s) (fc_out C s a).


Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Definition ret_std (s s' : fstate) : Prop :=
  fp_kept (s_fx s) (s_fx s') /\ regs_preserved (s_regs s) (s_regs s') /\ MR (s_L s') (s_A s') (s_mem s') (s_md s').

Definition heap_same (s s' : fstate) : Prop := s_L s' = s_L s /\ s_A s' = s_A s /\ s_md s' = s_md s.

Definition frame_eq (fp : Z -> Prop) (m m' : word -> option byte) : Prop :=
  forall x : word, ~ fp (bv_unsigned x) -> m' x = m x.

Definition urange (s : fstate) (lo len : Z) : Prop :=
  0 <= lo /\ lo + len <= 2 ^ 64 /\ forall i, 0 <= i < len -> writable_at zsegs (s_mem s) (lo + i) /\ ~ owned B (s_L s) (s_A s) (lo + i).

Definition bytes_zero (m : word -> option byte) (lo len : Z) : Prop :=
  forall i, 0 <= i < len -> mbyte zsegs m (lo + i) = Some (Z_to_bv 8 0).

Definition fld8 (m : word -> option byte) (a v : Z) : Prop := word_mem zsegs m a v.

Definition fld4 (m : word -> option byte) (a v : Z) : Prop :=
  forall k, (k < 4)%nat -> mbyte zsegs m (a + Z.of_nat k) = Some (Z_to_bv 8 (le_byte v 4 k)).

End c.

Record hstate := HS { h_L : layout; h_A : astate; h_mem : word -> option byte; h_md : Model }.

Definition hs (s : fstate) : hstate := HS (s_L s) (s_A s) (s_mem s) (s_md s).

Record scontract (Args : Type) := SC {
  sc_stk : Z;                                        (* bytes below the entry sp the call may use *)
  sc_a : Args -> list Z;                             (* the integer arguments a0, a1, ... *)
  sc_fp : hstate -> Args -> Z -> Prop;               (* the addresses outside whole blocks whose contents the
                                                        contract mentions: they must lie outside the call's stack area *)
  sc_pre : hstate -> Args -> Prop;
  sc_ret : hstate -> Args -> hstate -> Z -> Prop;    (* the heap view at return and the value of a0 *)
  sc_exit : hstate -> Args -> hstate -> Z -> Prop }. (* the heap view at the entry xpc of a no-return function *)
Arguments SC {Args}. Arguments sc_stk {Args}. Arguments sc_a {Args}. Arguments sc_fp {Args}. Arguments sc_pre {Args}.
Arguments sc_ret {Args}. Arguments sc_exit {Args}.

Definition s_noexit {Args} : hstate -> Args -> hstate -> Z -> Prop := fun _ _ _ _ => False.


Section c2. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Definition arg_regs (regs : bvmap 5 word) (l : list Z) : Prop :=
  forall i v, nth_error l i = Some v -> (i < 8)%nat -> getr regs (Z_to_bv 5 (10 + Z.of_nat i)) = Z_to_bv 64 v.

Definition abi_pre (s : fstate) (stk : Z) (l : list Z) : Prop :=
  frm_zero (@fp_csr (s_fx s)) /\ arg_regs (s_regs s) l /\
  call_pre_k B MR stk (s_L s) (s_A s) (s_regs s) (s_mem s) (s_md s).

Definition off_scratch (s : fstate) (stk : Z) (h : hstate) (s' : fstate) : Prop :=
  h_L h = s_L s' /\ h_A h = s_A s' /\ h_md h = s_md s' /\
  forall a, 0 <= a < 2 ^ 64 -> ~ scratch_k B stk (s_regs s) a ->
    mbyte zsegs (h_mem h) a = mbyte zsegs (s_mem s') a /\ (writable_at zsegs (h_mem h) a <-> writable_at zsegs (s_mem s') a).

Definition to_fc {Args} (S : scontract Args) : fcontract Args :=
  FC (fun s a => abi_pre s (sc_stk S) (sc_a S a) /\
                 (forall x, sc_fp S (hs s) a x -> ~ scratch_k B (sc_stk S) (s_regs s) x) /\ sc_pre S (hs s) a)
     (fun s a s' => ret_std API s s' /\
        (forall x, scratch_k B (sc_stk S) (s_regs s) x -> writable_at zsegs (s_mem s') x) /\
        exists h', off_scratch s (sc_stk S) h' s' /\ sc_ret S (hs s) a h' (bv_unsigned (getr (s_regs s') 10)))
     (fun s a s' xpc => MR (s_L s') (s_A s') (s_mem s') (s_md s') /\
        exists h', off_scratch s (sc_stk S) h' s' /\ sc_exit S (hs s) a h' xpc).

Definition s_holds {Args} (S : scontract Args) (pc : Z) : Prop := fc_holds (to_fc S) pc.

Definition rng (a n : Z) : Z -> Prop := fun x => a <= x < a + n.

Definition hsame (fp : Z -> Prop) (h h' : hstate) : Prop :=
  h_L h' = h_L h /\ h_A h' = h_A h /\ h_md h' = h_md h /\
  forall a, 0 <= a < 2 ^ 64 -> ~ fp a -> mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a /\
                      (writable_at zsegs (h_mem h) a <-> writable_at zsegs (h_mem h') a).

Definition hframe (fp X : Z -> Prop) (h h' : hstate) : Prop :=
  WF (h_A h') /\ bounded (h_A h') /\ layout_le (h_A h) (h_L h) (h_L h') /\
  (forall p n, In (p, n) (user_blocks (h_A h)) -> In (p, n) (user_blocks (h_A h')) -> ptr_addr (h_L h') p = ptr_addr (h_L h) p) /\
  (exists vm', h_md h' = with_vmmaps vm' (h_md h)) /\
  (forall a, (alloc_ceiling <= a < 2 ^ 64 \/ in_img B a) ->
     ~ owned B (h_L h) (h_A h) a -> ~ owned B (h_L h') (h_A h') a -> ~ X a -> ~ fp a ->
     mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a /\ (writable_at zsegs (h_mem h) a <-> writable_at zsegs (h_mem h') a)) /\
  (forall p n i, In (p, n) (user_blocks (h_A h)) -> In (p, n) (user_blocks (h_A h')) -> 0 <= i < n -> ~ fp (ptr_addr (h_L h) p + i) ->
     mbyte zsegs (h_mem h') (ptr_addr (h_L h) p + i) = mbyte zsegs (h_mem h) (ptr_addr (h_L h) p + i)).

Definition blk_at (h : hstate) (p : sptr) (a n : Z) : Prop := In (p, n) (user_blocks (h_A h)) /\ ptr_addr (h_L h) p = a.

Definition hrange (h : hstate) (lo len : Z) : Prop :=
  0 <= lo /\ lo + len <= 2 ^ 64 /\ forall i, 0 <= i < len -> writable_at zsegs (h_mem h) (lo + i) /\ ~ owned B (h_L h) (h_A h) (lo + i).

Definition h8 (h : hstate) (a v : Z) : Prop := fld8 (h_mem h) a v.

Definition h4 (h : hstate) (a v : Z) : Prop := fld4 (h_mem h) a v.

Definition hzero (h : hstate) (lo len : Z) : Prop := bytes_zero (h_mem h) lo len.

End c2.

End NativeWorldImage.
Arguments FC {Args}. Arguments fc_pre {Args}. Arguments fc_ret {Args}. Arguments fc_exit {Args}.
Arguments SC {Args}. Arguments sc_stk {Args}. Arguments sc_a {Args}. Arguments sc_fp {Args}. Arguments sc_pre {Args}.
Arguments sc_ret {Args}. Arguments sc_exit {Args}.
