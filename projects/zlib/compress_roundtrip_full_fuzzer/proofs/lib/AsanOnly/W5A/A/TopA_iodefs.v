(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/TopA_iodefs.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta 00ba8ef7f1349b3d66bb1b0b2ad766f6 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA. Local Notation symaddr x :=
  ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation mem := (word -> option byte).

Definition io_rw : list (Z * list cell) :=
  [ ((symaddr Symbols.Asan.s__ZN14__interception9real_readE), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_read))]); ((symaddr Symbols.Asan.s__ZN14__interception11real_fwriteE), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_fwrite))])
  ; (0xc4e30, [C8 (Z_to_bv 64 0)])
  ; ((symaddr Symbols.Asan.s__ZN14__interception11real_fflushE), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_fflush))])
  ; ((symaddr Symbols.Asan.s__ZN14__interception10real__exitE), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__exit))])
  ; ((symaddr Symbols.Asan.s__ZL24interceptor_metadata_map), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZZL28InitializeCommonInterceptorsvE12metadata_mem))])
  ; ((symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0x4a)%Z), [C1 (Z_to_bv 8 0)])     ].

Definition io_ro : list (Z * list cell) :=
  [ (0xbdea0, [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_asan_module_dtor)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s___do_fini))])
  ; ((symaddr Symbols.Asan.s_stderr), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s___stderr_FILE))])
  ; ((symaddr (Symbols.Asan.Sec.s_got + 0x30)%Z), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s___cxa_finalize)); C8 (Z_to_bv 64 0)])
  ; ((symaddr (Symbols.Asan.Sec.s_got + 0xcc0)%Z), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_stderr)); C8 (Z_to_bv 64 0)])
  ; ((symaddr (Symbols.Asan.Sec.s_got + 0xce0)%Z), [C8 (Z_to_bv 64 (symaddr RtSymsA.sec_asan_globals)); C8 (Z_to_bv 64 (symaddr (RtSymsA.sec_asan_globals + RtSymsA.secsz_asan_globals)))])
  ; ((symaddr (Symbols.Asan.Sec.s_got + 0xd20)%Z), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZL7preinit)); C8 (Z_to_bv 64 0xbdea0)])
  ; ((symaddr Symbols.Asan.s___dso_handle), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s___dso_handle))])
  ; ((symaddr Symbols.Asan.s__ZN14__interception12real_vprintfE), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_vprintf)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_vfprintf)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_vsnprintf))])
  ; ((symaddr (Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE + 0x18)%Z), [C4 (Z_to_bv 64 1)])
  ; ((symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0x54)%Z), [C1 (Z_to_bv 8 1)])
  ; ((symaddr Symbols.Asan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE), [C1 (Z_to_bv 8 0)])
  ; ((symaddr Symbols.Asan.s__ZN14__interception11real_memcmpE), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_memcmp))])
  ; ((symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0xfe)%Z), [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)])
  ; ((symaddr (Symbols.Asan.Sec.s_got + 0xcd0)%Z), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_stdout))])
  ; ((symaddr Symbols.Asan.s_stdout), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s___stdout_FILE))])
  ; ((symaddr Symbols.Asan.s__ZN14__interception11real_frexplE), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_frexpl))])
  ; ((symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0xfd)%Z), [C1 (Z_to_bv 8 1)])
  ; ((symaddr Symbols.Asan.s__ZN14__interception13real_strerrorE), [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_strerror))])
    (*            (          ,               F1): REAL(getcwd), the image's word = musl's getcwd + 0 (checked
       against the unstripped v6 ELF); read by __interceptor_getcwd (the getcwd J walk, ZL2W/DiagIoJG) *)
    ; ((symaddr (RtSymsA.s__ZN14__interception11real_getcwdE + 0x0)), [C8 (Z_to_bv 64 (symaddr (RtSymsA.s_getcwd + 0x0)))]) ].
(*         (gzio k1r RT edition,           item 3, HSE): REAL(strerror), set by the interceptors' start-up to musl's
   strerror        ; read by the strerror interceptor that gz_error reaches (I_strerrorL's serr_rt_cells). *)

Definition io_acc : list (Z * Z) :=
  [ ((symaddr (Symbols.Asan.Sec.s_rodata + 0x894)%Z), 10)
  ; ((symaddr (Symbols.Asan.Sec.s_rodata + 0x44e8)%Z), 4)
  ; ((symaddr (Symbols.Asan.Sec.s_rodata + 0x5584)%Z), 17)
  ; ((symaddr (Symbols.Asan.Sec.s_rodata + 0x5560)%Z), 128)
  ; ((symaddr (RtSymsA.sec_rodata + 0x943f)), 33)
  ; ((symaddr (RtSymsA.sec_rodata + 0xd50d)), 21)
  ; ((symaddr (RtSymsA.sec_rodata + 0xd522)), 23)
  ; ((symaddr (RtSymsA.sec_rodata + 0xf6a0)), 128)
  ; ((symaddr (RtSymsA.sec_rodata + 0x1053c)), 7)
  ; ((symaddr Symbols.Asan.s_xdigits), 16)
  ; ((symaddr (Symbols.Asan.s__ZN7__ubsan11ubsan_flagsE + 0x8)%Z), 16)
  ; ((symaddr Symbols.Asan.s_stderr), 8)       ].

Definition io_consts (m : mem) : Prop :=
  Forall (fun p => rw_cells asegs m (fst p) (snd p)) io_rw
  /\ Forall (fun p => ro_cells asegs m (fst p) (snd p)) io_ro
  /\ Forall (fun r => acc asegs m (fst r) (snd r)) io_acc.

Definition io_rngs : list (Z * Z) :=
  [ ((symaddr Symbols.Asan.s__ZN14__interception9real_readE), (symaddr Symbols.Asan.s__ZN14__interception9real_timeE)); (0xc4e30, 0xc4e38); ((symaddr Symbols.Asan.s__ZN14__interception11real_fflushE), (symaddr Symbols.Asan.s__ZN14__interception13real_sem_initE)); ((symaddr Symbols.Asan.s__ZN14__interception10real__exitE), (symaddr Symbols.Asan.s__ZN14__interception26real_pthread_attr_getstackE)); ((symaddr Symbols.Asan.s__ZL24interceptor_metadata_map), (symaddr Symbols.Asan.s__ZZL28InitializeCommonInterceptorsvE12metadata_mem)); ((symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0x4a)%Z), (symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0x4b)%Z));
    (0xbdea0, (symaddr Symbols.Asan.s__ZL7preinit)); ((symaddr Symbols.Asan.s_stderr), (symaddr Symbols.Asan.s_stdout)); ((symaddr (Symbols.Asan.Sec.s_got + 0x30)%Z), (symaddr (Symbols.Asan.Sec.s_got + 0x40)%Z)); ((symaddr (Symbols.Asan.Sec.s_got + 0xcc0)%Z), (symaddr (Symbols.Asan.Sec.s_got + 0xcd0)%Z)); ((symaddr (Symbols.Asan.Sec.s_got + 0xce0)%Z), 0xbf2c0); ((symaddr (Symbols.Asan.Sec.s_got + 0xd20)%Z), (symaddr (Symbols.Asan.Sec.s_got + 0xd30)%Z));
    ((symaddr Symbols.Asan.s___dso_handle), (symaddr Symbols.Asan.s__ZN14__interception11real_strlenE)); ((symaddr Symbols.Asan.s__ZN14__interception12real_vprintfE), (symaddr Symbols.Asan.s__ZN14__interception18real_clock_gettimeE)); ((symaddr (Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE + 0x18)%Z), (symaddr (Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE + 0x1c)%Z)); ((symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0x54)%Z), (symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0x55)%Z)); ((symaddr Symbols.Asan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE), (symaddr (Symbols.Asan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE + 0x1)%Z));
    (*                    (                    census (b)): the io cell's range at 1.4 is (       ,        ); the carried
       (       ,        ) was a half-moved 1.3.1 (       ,        ), reversed and so empty *)
    ((symaddr Symbols.Asan.s__ZN14__interception11real_memcmpE), (symaddr Symbols.Asan.s__ZN14__interception11real_memchrE)); ((symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0xfe)%Z), (symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0x100)%Z)); ((symaddr (Symbols.Asan.Sec.s_got + 0xcd0)%Z), (symaddr (Symbols.Asan.Sec.s_got + 0xcd8)%Z)); ((symaddr Symbols.Asan.s_stdout), (symaddr (Symbols.Asan.Sec.s_data_rel_ro + 0x678)%Z)); ((symaddr Symbols.Asan.s__ZN14__interception11real_frexplE), (symaddr Symbols.Asan.s__ZN14__interception9real_readE)); ((symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0xfd)%Z), (symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0xfe)%Z));
    ((symaddr Symbols.Asan.s__ZN14__interception13real_strerrorE), (symaddr Symbols.Asan.s__ZN14__interception10real__exitE)) ].

Section Get.
Variable m : mem.
Hypothesis H : io_consts m.
Lemma io_rw_at : forall a cs, In (a, cs) io_rw -> rw_cells asegs m a cs.
Proof. intros a cs Hin. destruct H as (X & _ & _). exact (proj1 (Forall_forall _ _) X (a, cs) Hin). Qed.
Lemma io_ro_at : forall a cs, In (a, cs) io_ro -> ro_cells asegs m a cs.
Proof. intros a cs Hin. destruct H as (_ & X & _). exact (proj1 (Forall_forall _ _) X (a, cs) Hin). Qed.
Lemma io_acc_at : forall a n, In (a, n) io_acc -> acc asegs m a n.
Proof. intros a n Hin. destruct H as (_ & _ & X). exact (proj1 (Forall_forall _ _) X (a, n) Hin). Qed.
End Get.

Ltac io_in := cbn [io_rw io_ro io_acc In]; repeat (first [ left; reflexivity | right ]).
