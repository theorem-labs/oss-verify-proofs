                                                                                                             
                                    
                                                                                                                                                                      
                                                                                                           
                                                             
                                                                                                                    
                                                                                                                   
                              
                                              
                                                                                                                   
                                                        
                                                                                                                     
                                                                                                                   
                                                                                                                    
                                                                                                
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require RTlsAuxvA.                                  
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanInit.                                                     
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase A_j2pStk A_j2pSym A_j2pStack.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

                                                                            
Definition find_mro (a v : zexp) : option mfact :=
  find (fun f => match f with
                 | MRo a' 8 v' => lf_eqb (lin a) (lin a') && lf_eqb (lin v) (lin v')
                 | _ => false end) asan_mem_facts.

Lemma bytes_at_conv8 : forall (m : mem) A A' x x', bytes_at asegs m A (word_to_le_bytes 8 (Z_to_bv 64 x)) ->
  A = A' -> x = x' -> bytes_at asegs m A' (le8 (Z_to_bv 64 x')).
Proof. intros. subst. assumption. Qed.

Lemma bytes_at_cons8 : forall (m : mem) A w ws, bytes_at asegs m A (le8 w) -> bytes_at asegs m (A + 8) (u64s ws) ->
  bytes_at asegs m A (u64s (w :: ws)).
Proof.
  intros m A w ws H1 H2. cbn [u64s]. apply bytes_at_app. split; [exact H1|]. rewrite length_le8. exact H2.
Qed.

Ltac jro en inp w V m mo J :=
  lazymatch goal with
  | |- bytes_at _ _ ?A (le8 (Z_to_bv 64 ?x)) =>
      let a := reif V A in let ve := reif V x in
      let f := eval vm_compute in (find_mro a ve) in
      lazymatch f with Some ?F =>
        eapply bytes_at_conv8; [ exact (j_find en inp w V m mo J F ltac:(vm_compute; reflexivity)) | jeq | jeq ]
      end
  end.

                                                                                                       
                                                                                                               
                                                                                                  
Lemma launch_rnd : forall en inp, valid_sp (en_sp en) -> valid_argv (in_argv inp) -> valid_envp (in_envp inp) ->
  entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp ->
  bytes_at asegs (MainEntry.launch_mem en inp)
    (InitMem.rnd_addr (kb_rseq (in_kernel inp)) (en_sp en) (in_argv inp) (in_envp inp))
    (at_random_bytes (ed_random (en_draw en)))
  /\ InitMem.geom_ok (kb_rseq (in_kernel inp)) (en_sp en) (ed_top (en_draw en)) (in_argv inp) (in_envp inp)
       (in_execfn inp)
  /\ bv_unsigned (ed_top (en_draw en)) <= sp_window_hi.
Proof.
  intros [sp brk0 mbase draw] inp Hsp Hva Hve LOK. cbn [en_sp en_brk en_mmap_base en_draw] in *.
  rewrite MainEntry.launch_mem_eq. split; [|split].
  - exact (proj1 (proj2 (proj2 (proj2 (proj2 (AsanInit.pieces _ _ _ sp brk0 mbase inp draw Hsp LOK)))))).
  - exact (InitMem.geom_of_launch Sv48 inp sp brk0 mbase draw LOK).
  - exact (InitMem.top_of_launch inp sp brk0 mbase draw LOK).
Qed.

                                                                                        
Lemma rauxv_listA_bytes8 : forall vs r rnd, 8 * Z.of_nat (length (rauxv_listA vs r rnd)) = Z.of_nat (auxv_size r).
Proof. intros vs [|] rnd; rewrite rauxv_listA_length; reflexivity. Qed.

Section JAUX.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
                                                                                                              
  Hypothesis HSP : valid_sp (en_sp en).
  Hypothesis HVA : valid_argv (in_argv inp).
  Hypothesis HVE : valid_envp (in_envp inp).
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp.
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation ARGV := (in_argv inp).
  Local Notation ENVP := (in_envp inp).
  Local Notation RZ := (kb_rseq (in_kernel inp)).
  Local Notation RND := (rnd_addr (kb_rseq (in_kernel inp)) (en_sp en) (in_argv inp) (in_envp inp)).
  Local Notation VS := (map bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.RTlsAuxvA.auxv_valsA
                          (launch_auxv inp (en_sp en) (en_mmap_base en)) AImg.a_phdrs
                          (Z_to_bv 64 (Z.of_N AImg.a_init_pc)) (in_uid inp) (in_gid inp) (in_hwcap inp)
                          (Z_to_bv 64 (InitMem.xfn_base (ed_top (en_draw en)) (in_argv inp) (in_envp inp)
                                                         (in_execfn inp))))).
                                                                
  Hypothesis HSEC : SECRET = entry_secret en.

                                                                                                                     
                                                                                                                    
                                           
  Lemma j_hsb : bytes_at psegs m (RND + 8) (le8 (Z_to_bv 64 SECRET)).
  Proof using HSEC HSP HVA HVE J LOK.
    pose proof (proj1 (launch_rnd en inp HSP HVA HVE LOK)) as B7.
    rewrite at_random_bytes_split in B7. apply bytes_at_app in B7 as [_ B7].
    rewrite length_le8 in B7. change (Z.of_nat 8) with 8 in B7.
    rewrite HSEC. unfold entry_secret, draw_secret.
    apply (j_wrap_bytes en inp w V m mo J); [|exact B7].
    intros k Hk. rewrite length_le8 in Hk. unfold MainEntry.hidden_arg. cbv zeta. right. left. lia.
  Qed.

                                                                                                                    
                                                                                                                 
                                                          
  Lemma j_amp_auxv : rauxv_okA m usp.
  Proof using HAT HSEC HSP HVA HVE J LOK.
    pose proof (j_Vsp _ _ _ _ _ _ J) as SP.
    pose proof (j_V1 _ _ _ _ _ _ J) as E1. pose proof (j_V2 _ _ _ _ _ _ J) as E2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.RTlsAuxvA.auxv_cells_listA en inp m
                  (j_auxv _ _ _ _ _ _ J)) as AB.
    destruct (launch_rnd en inp HSP HVA HVE LOK) as (_ & GEO & TOPH).
    pose proof (MainEntry.launch_bounds en inp HSP HVA HVE LOK) as (_ & _ & _ & ULO & _).
    pose proof (InitMem.head_len_ge RZ ARGV ENVP) as HLG.
    pose proof (rauxv_listA_bytes8 VS RZ RND) as L8.
    unfold rauxv_okA.
    exists (usp + 8 * Z.of_nat (length ARGV) + 8 * Z.of_nat (length ENVP) + 24), VS, RZ, RND.
    split.
    { rewrite <- SP, <- E1, <- E2. jsym1 en inp w V m mo J. }
    split; [exact AB|].
    split; [exact j_hsb|].
    rewrite L8. unfold InitMem.geom_ok in GEO. unfold sp_window_hi in TOPH.
    unfold rnd_addr, InitMem.argc, InitMem.envc, InitMem.lsb in *.
    repeat split; lia.
  Qed.
End JAUX.
