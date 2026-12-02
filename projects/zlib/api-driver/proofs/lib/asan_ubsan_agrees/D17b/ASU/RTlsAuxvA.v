                                                                                                                                                                                                                                                                             
                                                                                                               
                                                                                                  
                                                                                                       
                                                                                                                 
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
Import ListNotations.
Open Scope Z_scope.

                                                                                          
Definition auxv_valsA (la : LaunchAuxv) (ph : PhdrInfo) (entry uid gid hw xfn : word) : list word :=
  [la_sysinfo_ehdr la; cw_l1i_size (la_cache la); cw_l1i_geom (la_cache la); cw_l1d_size (la_cache la);
   cw_l1d_geom (la_cache la); cw_l2_size (la_cache la); cw_l2_geom (la_cache la); cw_l3_size (la_cache la);
   cw_l3_geom (la_cache la); la_minsigstksz la;
   hw; Z_to_bv 64 4096; Z_to_bv 64 100;
   Z_to_bv 64 (Z.of_N (ph_addr ph)); Z_to_bv 64 (Z.of_N (ph_ent ph)); Z_to_bv 64 (Z.of_N (ph_num ph));
   Z_to_bv 64 0; Z_to_bv 64 0; entry; uid; uid; gid; gid; Z_to_bv 64 0; xfn].

Lemma auxv_words_listA : forall la ph entry sp top argv envp execfn uid gid hw,
  InitMem.auxv_words la ph entry sp top argv envp execfn uid gid hw
  = rauxv_listA (map bv_unsigned (auxv_valsA la ph entry uid gid hw (Z_to_bv 64 (InitMem.xfn_base top argv envp execfn))))
                (la_rseq la) (InitMem.rnd_addr (la_rseq la) sp argv envp).
Proof.
  intros. unfold InitMem.auxv_words, auxv_entries, rauxv_listA, auxv_valsA.
  destruct (la_rseq la); cbn [flat_map map nth app fst snd]; rewrite ?Z_to_bv_bv_unsigned; reflexivity.
Qed.

                                                         
Lemma auxv_cells_listA : forall en inp m,
  MainEntry.auxv_cells en inp m ->
  bytes_at AImg.asegs m
    (bv_unsigned (en_sp en) + 8 * Z.of_nat (length (in_argv inp)) + 8 * Z.of_nat (length (in_envp inp)) + 24)
    (Arr.u64s (rauxv_listA
       (map bv_unsigned (auxv_valsA (launch_auxv inp (en_sp en) (en_mmap_base en)) AImg.a_phdrs
                          (Z_to_bv 64 (Z.of_N AImg.a_init_pc)) (in_uid inp) (in_gid inp) (in_hwcap inp)
                          (Z_to_bv 64 (InitMem.xfn_base (ed_top (en_draw en)) (in_argv inp) (in_envp inp) (in_execfn inp)))))
       (kb_rseq (in_kernel inp))
       (InitMem.rnd_addr (kb_rseq (in_kernel inp)) (en_sp en) (in_argv inp) (in_envp inp)))).
Proof. intros en inp m H. unfold MainEntry.auxv_cells in H. rewrite auxv_words_listA in H. exact H. Qed.

                                                       
Lemma auxv_listA_bytes : forall vs r rnd,
  Z.of_nat (length (Arr.u64s (rauxv_listA vs r rnd))) = 8 * Z.of_nat (length (rauxv_listA vs r rnd)).
Proof. intros. rewrite Arr.u64s_length. lia. Qed.
