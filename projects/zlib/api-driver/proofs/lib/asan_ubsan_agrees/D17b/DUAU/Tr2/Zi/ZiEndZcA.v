                                                                                                                   
                                                                                                                                                                                                             
                                                                                                                   
                        
                                                                                                                     
                                                                                                                  
                                                                                                             
                                                                                                             
                                                                                                               
                                                                                                            
                                                                                                                
                                                                                                              
                                                                                                            
                 
                                                                                                                 
                                                                                                                      
                                                                                                          
                                                                                                                  
                                                                                                                      
                                                                       
                                                                                                                  
                                                                                                                   
                                                                                      
                                                                                                
                                                                                                                 
                                                                                                            
                                                                                                 
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitE0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_iendF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdEndA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA7.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import ZiEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import ZiEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import ZiEndA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcFreeA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcFreeAW.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiEndZcA () := KReplay.lz_vm "#$^TI<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr25AsanW5ABase7alayout00C9!t'[LibA5ExecF9footprintI!st[7DslSpec6DState6dstate!tm_Spec8AsanCtrl4aptrI8!tk^Zlib2zt00!sld4zobj00!vI\3DUA6ModelA7P!vL$A00I47Corelib4Init9Datatypes4list!sF?prod!sF/7Numbers7BinNums1Z00!z@v6ablock00I45stdpp9bitvector;definitions2bv00K!tk=N02!sD=8positive!sKI3!vC<6option!vE@N!xA^!{d'7ZHooksD3zev00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!uVG1!xs=uni!y;$!t?9?!s<2>!tO$!sE+=machine_!}j'!yDi2Zi:A_iendStmt8aieA_geoC;!t+h8ArmStmtA8ab3_addr!u,x7!u,$fpC!|Po=AMalloc_iface5AHEAPC!#3Ue5psa_mC!y<;3app!sC,5Lists7ListDef3map!w`s9to_!#3+$!wakSp7LibRepA8lbl_relAC!#:Pi8d_!ty$s!|s25Logic2eq!{~m!u<,5bmapAK!#4eB1!y3]Lib3Mem7mem_invC:!u9d6DAUImg5psegs!tg`5Frame3st!y6k3D6A8RtCellsA9rt_c!s0$C56Stdlib6ZArith6BinInt1Z2le!sB<3add!uT`8RunConst4ATOP!#;I=Z02C!#=6t;AFREE_STACK!t,v6al_top!#ETf3rng!wM=subC4!sC&!#4a$4List2InK!#Ai@!vsw8!vs%PC!#9bw9A_IE_RA_W!uQB1!uQv4al_U!s~v7ab!#=4n!t%3siz!}z=6modulo!}2@1!#7|ulremA!#@vw!ue$!#4D^4Step8rw!#5q$!#Cp{_strm!#<873and00!#79=t!~j=powI!#9g_Cells4cell00K!spk1C!#Lp?7Z_to_bv!t>l2!ypj7ShadowA4shz!#Ijx7IE_HEAD!t'|SYNC!#?ie5munch!#6s<prod!#Bca!t7&wmono!v,x:!#Ko$rame!#6io7AFpZone3fpkI!#Zk_5Stdio9stdout_s!#]R^!#Lb,6psa_so!ujp!#N^0:aheap_pres!t4~3aci!#G,m5ImplA7implMD!#M;d!#X#&7replayD!x$g8am!uv$!ssh6afreeD!#Otj9s!#Ou&!vYl:blk_remov!#=X`6M!tp$2MS!#N;fmkR!#FJ~A_S!#:Li5RTlsA6RATP_A!#;Hq3SHB!syr9s!s-$_of!#U4C2!#Pu`PropExec7seg_rom!u?kLayoutA:HIGHMEM_LO!t$r8amem_rng!#Yh8or!#C&]!#eg73!{Px4A_IEC!u975proj1!sA83notC!#f+X5wview!#[Xc2wa!#^$9x!#=/^!t+&3mr!#Y4i7ATOP_lo!stohi!xxm7ZiEndA28aie_rasA!#P^l8!#P^%P8bmapA_In!u,ld7ZdEndA5<In_LBL_heapA!t,t2<ablk3_fact!v8l!#W\0blkC!#Em_9AsanEmbed4shad!ssk5shlen!uiv=!#jq$_!#9W$!{/m8!{/$ZcA7In_LOFK!#Fk}?AI!#B=$_bounds!vEv7AIMG_HI!}Em9A_z!u:$A>!#G}%_prefix!#3Sm!#9M$F>aieA_enterW_ok!#X`;>pow_pos_nonne!#<784True!#Yh=:pow!sf&K!#oa:!#yp<:comparison!t2>7!sL%eI!#fH&9micromega:ZM!s1';!s\%!v`$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op205!#X@<unit!t8G7!v9<8B!u#&C!xb@CZ!sT$Checker_sound!$$u<bool!$+}-!sF81!t@A=!t@0C!y^<4fin!#8\\6Common7RunDraw:atop_range!t@69SatDivModCZ_mod!}E&!s,&!|d=div_mod!#d_<mul!sC=div!sC<=mod_pos!#7F$!sMAneg!sM25!uL$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#4y<!#_o`9LiaTuning9zify_doneK!yG@!#4E/2!|iD5Psatz06!sOK2!{5<3nat!sEC1!u2N1!#6Q?3!sD@2!#4sE8!sJF3!#3ZD2!#4lH!spF3!t_F6!#Cw\!$A7,evtF!ya$!#Ak}8AI!#f^$!y$,!$1:06Forall!#{@q!tS1=aclient!#4z&!zZ;fst!sC=sndK!#UJ:1!u3~A!u3'ap!#73&!#Idi6ASHOFFK!#FFt!$A^&1!t&ykind!~;H7!}LI!#>rE5!sIE4!#FH75False!#>>-!{f9!#}ikZc8ZcFreeAW;ade_zcfree!#S,lc7!t,&8A_ZCFREE!#7tM3!#9WJ4!w6>3Pol01!$%W?3!#]W78eq_ind_r!#{C@;bv_unsigned!#ilf<!ss'_lit!uwK5!sOK7!#XOtB!$&I&_pres_blk!$9E<6of_nat!#lE`Cells:!tA%sizeC=!#QSj!#Uw'4Walk:zshz_keepA!#;:~AI_fakez!#\&vscl!$3]xl!u&$!w@{<!$Jq%_fpkZ!#Vzt;!t,$zfw_ok!}ig6ret_pc!sqg;!sq%_even".
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size.
Local Notation wz z := (Z_to_bv 64 z).

                                                                                                 
Lemma In_LOFK : forall (LO X : list ablk3) (FK : list ablock) b,
  In b (map to_ablock LO ++ FK) -> In b (map to_ablock (LO ++ X) ++ FK).
Proof.
  intros LO X FK b H. apply in_app_or in H as [H|H].
  - apply in_or_app; left. rewrite map_app. apply in_or_app; left. exact H.
  - apply in_or_app; right. exact H.
Qed.

Section Walk.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI).

                                                                                               
  Lemma zshz_keepA : forall L RNG st L' RNG' st' (LB LB' : list ablock) SP (m m' : mem) (bzb : ablock) P len,
    AHEAPa L RNG st LB m -> AHEAPa L' RNG' st' LB' m' -> In bzb LB -> In bzb LB' -> apres LB' SP m m' ->
    ab_addr bzb <= P -> P + len <= ab_addr bzb + ab_size bzb -> 0 <= P -> 0 < len ->
    shz0 psegs m P len -> shz0 psegs m' P len.
  Proof.
    intros L RNG st L' RNG' st' LB LB' SP m m' bzb P len HA HA' IN IN' KP B1 B2 P0 L0 SZ.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shz0_keepA m m' P len SZ P0 L0).
    intros a' Ha'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA' IN') as (BB0 & _ & BBT).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BB0.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct bzb as [[p|cl] A n]; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in *.
    - destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HA IN HA' IN' ltac:(lia)) as [E W].
      apply A_zallocA.rd_keep_eq; [exact E| intros _; exact W].
    - destruct (KP (shadow_of a')) as [E W].
      + unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + right; right; right. exists a'. split.
        * right; right. exists cl, A, n. split; [exact IN'| lia].
        * symmetry. apply A_sitesA.shad_shadow_of.
      + apply A_zallocA.rd_keep_eq; assumption.
  Qed.

                                                                                                                   
                                                                                                                                                       
                                                                                                                   
                           
  Lemma aieA_fp_fpkZ : forall Lay RNG RNG' st (LO LBL : list ablk3) (FK : list ablock) (m : mem) (bzb : ablock)
      (kS : ablk3) sp pv,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.sclr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake Lay) 11571200 ->
    AHEAPa Lay RNG' st (map to_ablock (LO ++ LBL) ++ FK) m -> In bzb (map to_ablock LO ++ FK) -> In kS LBL ->
    ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb ->
    ab3_addr kS + 96 <= ab3_addr kS + ab3_size kS -> HIGHMEM_LO <= sp - 64 ->
    aieA_fp RNG sp pv (ab3_addr kS) -> aieA_fp RNG' sp pv (ab3_addr kS).
  Proof.
    intros Lay RNG RNG' st LO LBL FK m bzb kS sp pv K SCF HA IZ IS Z1 Z2 S1 SPL (F1 & F2 & F3 & F4 & F5 & F6).
    destruct (blk_rng_fpkA AI Lay RNG RNG' st _ m bzb (pv + 56) 32 4 K SCF HA (In_LOFK LO LBL FK bzb IZ)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                      Z.div_mod_to_equations; lia)
                F3 F4) as (R3 & R4).
    destruct (ablk3_rngA AI Lay RNG' st _ m kS (ab3_addr kS) 96 12 HA (In_LBL_heapA LO LBL FK kS IS)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                      Z.div_mod_to_equations; lia)) as (R5 & R6).
    refine (conj _ (conj _ (conj R3 (conj R4 (conj R5 R6))))).
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F1|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_img.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F2|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_hm. unfold HIGHMEM_LO in SPL. lia.
  Qed.

                                                                                                                   
  Lemma aieA_fpz_fpkZ : forall Lay RNG RNG' st LB (m : mem) (bzb : ablock) sp pv S,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.sclr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake Lay) 11571200 ->
    AHEAPa Lay RNG' st LB m -> In bzb LB ->
    ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb -> HIGHMEM_LO <= sp - 64 ->
    aieA_fp RNG sp pv S -> aieA_fpz RNG' sp pv.
  Proof.
    intros Lay RNG RNG' st LB m bzb sp pv S K SCF HA IZ Z1 Z2 SPL (F1 & F2 & F3 & F4 & _).
    destruct (blk_rng_fpkA AI Lay RNG RNG' st LB m bzb (pv + 56) 32 4 K SCF HA IZ
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                      Z.div_mod_to_equations; lia)
                F3 F4) as (R3 & R4).
    refine (conj _ (conj _ (conj R3 R4))).
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F1|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_img.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F2|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_hm. unfold HIGHMEM_LO in SPL. lia.
  Qed.

                                                                                                 
  Lemma aie_stZ : forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : mem) (sp lo pv opq : Z) (b : N) (blk : ablk3)
      (y3 y5 y6 y7 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    bmapA (d_blocks d) LBL b = Some blk ->
    mem_inv psegs m -> stk psegs m lo (sp - 64) -> ATOP + 4096 <= lo -> lo + 64 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK <= sp -> sp mod 16 = 0 ->
    sp <= al_top Lay -> 0 < pv -> pv + 112 <= lo ->
    rng RNG lo (al_top Lay - lo) -> In [AFREE_PC; A_IE_RA_S] (al_U Lay) ->
    (forall (RNG' : footprint) (st' : PStateA) (m' : mem)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->                                   
       AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) m' -> psa_so st' = psa_so st ->
       mem_inv psegs m' -> stk psegs m' lo (sp - 64) ->
       apres (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) (sp - 64) m m' ->
       implMDA RNG' (replay [] (sd_blocks d (blk_remove b (d_blocks d)))) st' Q
         (MS (mkR (wz A_IE_RA_S) (wz (sp - 64)) y3 (wz RATP_A) t0' t1' t2' (wz (pv + 56)) (wz (pv + 72))
                  a0' a1' a2' a3' a4' a5' a6' a7'
                  (wz (pv + 80)) (wz SHB) (wz (shadow_of (pv + 56))) (wz (shadow_of (pv + 72))) y22 y23 y24 y25 y26 y27
                  t3' t4' t5' t6')
             FR (wz A_IE_RA_S) fc None m' (seg_rom psegs))) ->
    implMDA RNG (replay [ZF b] d) st Q
      (MS (mkR (wz A_IE_RA_S) (wz (sp - 64)) y3 (wz RATP_A) y5 y6 y7 (wz (pv + 56)) (wz (pv + 72))
               (wz opq) (wz (ab3_addr blk)) y12 y13 y14 y15 y16 y17
               (wz (pv + 80)) (wz SHB) (wz (shadow_of (pv + 56))) (wz (shadow_of (pv + 72))) y22 y23 y24 y25 y26 y27
               y28 y29 y30 y31)
          FR (wz AddrAU.f_zcfree) fc None m (seg_rom psegs)).
  Proof.
    intros Lay RNG d st LO LBL FK m sp lo pv opq b blk
      y3 y5 y6 y7 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 FR fc Q
      HA LR BM MI ST LOA LOS SP16 STOP PV0 PVL FSTK U2 K.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    pose proof (proj1 ST) as LO0.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof aie_rasA as (_ & _ & _ & RS1 & RS2 & RS3).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    change (wz AddrAU.f_zcfree) with (wz ZcFreeA.A_ZCFREE).
    eapply (ZcFreeAW.ade_zcfreeA AI RESV Lay RNG d st LO LBL FK m);
      [exact HA| exact LR| exact BM| exact MI| exact ST| lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia
      | Z.div_mod_to_equations; lia| lia
      | rewrite unsigned_lit by lia; exact U2| rewrite !unsigned_lit by lia; lia| rewrite unsigned_lit by lia; lia
      | rewrite unsigned_lit by lia; exact RS3| exact FSTK| ].
    intros RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP.
    rewrite ret_pc_even by lia.
    exact (K RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP).
  Qed.

                                                                                                       
                                                                                            
  Lemma aie_winZ : forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (sp lo pv opq mode : Z) (b : N) (blk kS : ablk3)
      (bzb : ablock) (rest : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zev)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32) (Q : unit * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.aieA_geo sp lo pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.aieA_fp RNG sp pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS) ->
    AHEAPa Lay RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL b = Some blk ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> rt_cellsA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + 64 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK <= sp -> sp <= al_top Lay -> pv + 112 <= lo ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (al_top Lay - lo) -> In [AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.A_IE_RA_W] (al_U Lay) ->
    In bzb (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock LO ++ FK) -> ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb -> pv mod 8 = 0 ->
                                                                                                          
    In kS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremA b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 96 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 56) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.aie_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_zcalloc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_zcfree opq) ->
    0 <= opq < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz pv); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz mode)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk))] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 56) 32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS) 96 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.IE_HEAD <= mode <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.IE_SYNC ->
    (forall (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (m1 m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (jk : list byte)
            (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 64, sp)] m m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.aieA_frame sp m1 jk x1 x8 x9 x18 x19 x20 x21 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->                                   
       AHEAPa Lay RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st') (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremA b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 64) ->
       apres (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremA b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) (sp - 64) m1 m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pv + 56) 32 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG' (replay rest (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.blk_remove b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)))) st' Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.A_IE_RA_S) (wz (sp - 64)) x3 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0' t1' t2' (wz (pv + 56)) (wz (pv + 72))
                  (wz opq) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_zcfree) a3' a4' a5' a6' a7'
                  (wz (pv + 80)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 56))) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) x22
                  x23 x24 x25 x26 x27 t3' t4' t5' t6')
             FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_zcfree) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (replay (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF b :: rest) d) st Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz sp) x3 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_iendStmt.A_IE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZiEndZcA ()) [] "#0s}p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3p'4p'5g0000g001MS10g002[g003lS11g0058S12g006>S13O3S14g007FS15g008TS16g0094S17Q17Q!sY$9TS18O2Q18O2S19O1S1:Q1:Q!sQ$:2S1;O1g00;NS1<g00<1S1=g00<OS1>Q!s%1g00=4S1?O1O1S1@O1S1AO1S1BO1S1CO1S1DO1S1EO1S1Fg00=YS1GQ1<Q1=Q1A!s\%HO1S1IpB1000S1JQ18!s%/g00>;Q19!s%$;!tr%>YS1KO1Q1F!s%tg00?hQ!uf$@TS1L!u]$!uU&M!tA$O2!u6'CO1O1Q17g00A9S1NQ14O2S1OQ15Q!wo$AYS1Pp-0!uR%!s+5g00B`S1QfXfWfVg00D>S1RfQO1O4g00EWS1Sf`fYfWQ1RfR!s=&G4S1Tp,2rcp,2AIfbfag00HUS1Uf_!x$$I_S1VQ1;g00J<S1W!vZ%g00JXS1XQ1VQ19f^f]O3O4f\O3f[O7g00L2g00MMS1YQ11Q12Q13faO4f^O2g00N^S1ZQ1GQ19!t3$O8Q!sO/bO4f_fWO3g00PPS1[Q19fVO2!s7$Q2S1\g00R;S1]!sv&SKS1^Q1]f_f]f^!uP$TRS1_f`!t,$V0S1`g00VLS1ag00ViS1b!ul$!sE$X4S1cQ!zN4Q1DO1!s$,S1dO1S1eO2S1ff_O2Q1`Q1aQ1af`Q1c!sT$S1g!t^$XRS1hO2fa!sL$fbg00Z1S1ifjO1!s_'faQ!tD3L!s%$!y8&j!tE'k!s,%lO2fb!t+$[KS1mfkfcg00\SS1nQ1iflO1fc!vA&]0S1oQ16Q18!uW$]GS1p!{f%]gS1qQ!s4'_CS1rg00`bS1s!sT$O3!sh$aBS1tfmO1O3Q1oQ1;f^!xY$;Q!xp'Q1XfjO4fhO3O3Q!v}$bZS1uf_O1fe!u[+fQ1lO2!vF$u!wT&d5S1vf`O1O2O2Q1Z!tY%ePS1wfg!v2$!~U$x!ub$f0S1y!tS&9!uh$fNS1zfe!yG0pO4fm!tW&!t:$RfdO1Q!xD6!v~,{O1S1|O1S1}!w0'~!tx&!sd$g00gfS20fd!tx%g00i?S21Q1]fmQ1afj!t-$kO1S2!sE%jJS23Q1Rfe!tJ0L!s+-!xS+!s//!s>/MO1S24O1S25!z;/!tp&26!s737!t74!s/$!sO58fiO4!|$$khS29!vG$yfj!u/$lCS2:fjg00l_S2;!sy'!vG%2<Q1gO2S2=!wv$!uw%oQ1RfgO1Q1pg00m<S2>g00nFS2?g00oPS2@Q1EflO2!sJ$Q2>g0106S2AQ!s@%j!s@%sQ2>!z3%O4!t%&p!wI&h!x/2!v4%B!tb%CO1S2DO2!t&%Q2?!s}%Q1Rfi!wu$!t&/4g011@S2EQ1]fqQ1afnQ2!z:$cQ1!sp$FO4Q!sE%rQ1RfjO1Q1~O4Q!vF$g012Tfn!~%%ng014!zx&0Q15Q1J!s%$6Q1HO1S2G!#8gH15NS2H!}>$7!#::$O2S2Ig016WS2!#:V'np+01E!wF$!s0$O4!uM$IO1S2KO3p+01Ff>O3g0177S2LQ1]p+01Gf?!s:$8@S2M!s7%@f>f|fwfvfnfmflfkO:g019`S2N!#8M$+01Pp+01OfCO4Q!#8c-p+01QfDQ1UfCO1!~e5!#8R$p+01MQ1zp+01D!}S/!s{$O4p+01L!xW%p+01KO3fAO7Q1Zg01;9S2Og01<IS2PfDO1Q2!tZ%!#4-$\Q1]fCO2Q!#82$D!sf$!v;&L!v;$!xQ$=TS2Q!u,$g01?:!u7,O2S2R!u-?Q!u-&H!u-3S!t{%P!u-,OO3!tH&M!tH$fFfEO6!yS&FQ1a!tc%22O2S2SQ2F!ti$@YS2TQ1OfJg01B2S2U!yQ$!t8&g01CC!t}&4RESVO2S2Vg01DPS2W!#:F%p+0!yO$E[S2X!ts0Ug01FmS2YQ1!sL$J!u<3UO4O3O5O8fIffg01HAS2Zg01IHS2[!|G%g01JOS2\O2S2]!|Z'!u]$O!w#%!z>$D!sS+KnO2S2^fEfDfC!sV'!ur$M!ur&_O2!s>2!#74/LQ1@O1S2`O1S2a!#4S&bO2S2c!s`'!vi$!sm,R!wi$O1!s8+2!|C$dfBfAf@f?f>!t??>!#6Z%e!#5i+f!#5#$!uI&MBO2S2g!s6+NUS2hQ2_!t?/hQ2cO1O2frfqfpfo!|[$=f<f;f:OOfhQ2dfgg01OnS2iQ1FO1S2jfGg01PPS2kQ1]O1O7O6!#CK:!s+Gi203t6'pB1120i213t5!s3%1i223t4!s3%2i233t3!s3%3i243a7!s3%4i253a!sg&5i263a!sg&6i273a!sg&7i283a!sg&8i293t2!s3%9i2:3t1!s3%:i2;3t0!s3%;i2<2jk!s2$<i2=2m!s>%=i2>2m1!s2$>i2?3st!s?%?i2@4RNG!s4%@fKQ1Qftfs!#7,$mO1!#7&&Q1aft!}#%uO2!s:$ZQ18Q1wfu!xV$BO1S2lO2Q1yO3!sZ%fuQ2;Q2<!sF$LQ25O1S2mO1S2!z{$o!sn&`g01Q^S2pQ1nfu!{T&Q29Q2:Q1yfs!t=2sQ1x!t5,g01S8S2qfs!#@v$!s8$TPS2r!u'&!s>%ft!#94$ufs!t+0Q1Rfn!yw%!t1,!s;&!t60Q2q!s=+~!sg&r!#@{+!s>'S2s!t9+!t&+!sU1fsQ!#<#$!tH'1`Q2s!s?&2O2!sV'1`Q!#G;8!s%5!#@`1LQ!#B0&!s$CS2t!ux1`Q2t!w8$!s0%t!t]%!s$;Q!#6R$}Q!#6M0Q2VQ!#65'Q1pQ1Kg01TjS2ufqO1fmO3f|O8f{fNQ2ZQ2[fl!#?{%vO2fkQ2^fjfifhfgff!s?&tO2fefdfcfbfaf`f_f^f]f\f[fZfY!#N0$fUfTfSfRfQOOfP!#3L'V9O2S2vfOQ2jfwQ!~b-f0!wW&v!{>%w!z#2xQ!{63xQ!zs,Q!zn%x!zn4v!sm2v!y^3fv!zi'!y&,!s9%!tQ$1`fxfvO!zd3q!zd7q!zd9q!zd:!s>'S2w!t9+!t&+!t`4!zd'q!zd+w!s?&!zd1!yZ%q!yZ1v!yZ+wO2S2xO!y]@!vM-y!w<4y!w<5y!w<4!x'3w!w<4w!w<5!s9%f!sO$`f!sk$!w<2r!w<7r!w<9r!w<:!s>'S2y!t9+!t&+!t`4!w<'r!w<+y!s?&!w<7!tn+2x!w5&!w0BTQ1Op+01B!}jEQ2ufuO1fq!#Ff$AO8p+01@fR!}k&p!}R&zO2foQ2^!#FW&fj!s?&xO2!}}'!}sEOOfTQ2vfSQ2jf{!}^3!xE'{!y44|!y45|!y44z!y42z!y44z!y45!s9%f{!wy%|fzO!y43u!y47u!y49u!y4:!s>'S2z!t9+!t&+!t`4!y4'u!y4+z!s?&!y47u!}J1z!}J+{O2S2{O!y>>!vz$}!vz5}!vz4{!vz2{!vz4{!vz5!s9%f|!ug%}f{O!vz3v!vz7v!vz9v!vz:!s>'S2|!t9+!t&+!t`4!vz'v!vz+|!s?&!vz7!tn+2{!vs&|O!vn>!}-'F!}-IyO1fu!}-%E!}-%DfV!}-&t!|m&~O2fsQ2^!#G2+!s?&|O2!}@'!}6EOOfXQ2vfWQ2j!~>$!#;i3!s<&!xx2!~q$!x{4~!x{2~!x{4~!x{5!s9%!t5$!w?$!t%$f~O!y%3y!y%7y!y%9y!y%:!s>'S2}!t?2!t0+!tl4!y/'y!y/+}!s?&!y/7y!}'1~!}''!t=&S2~!y<=!v}1B!v}3!u$'!uy-!wc%!uw2!s;&!w-2!s<,!uf$!up+B!s}&!w42z!w47z!w49z!w4:!s>'S30!tB2!t0+!tr7!w7'z!w7'30!sB,!w:7!tz+2~!w3,A!w-=!}D'J!}DI}O1fy!}D%I!}D%HfZ!}D&x!#S1+CO2fwQ2^fvfu!#M[%!sB+AO2!#Qh,!}RBOOf\Q2vf[!}J&D!#F54!y;+D!y;7C!y;5C!y;7C!y;8C!y;+D!ww+!uW'!y;2}!y;7}!y;9}!y;:!s>'S31!tB2!t0+!tr7!y;'}!y;+1!sB,!y;7}!}O0!vE'!s3+DO2S3!yH<!v{-D!v{5D!v{7D!v{8D!v{+E!u_+F!s}&!v{2~!v{7~!v{9~!v{:!s>'S33!tB2!t0+!tr7!v{'~!v{+3!sB,!v{7!tz+3!vq-E!vl;!}6'N!}6Hp+01BO1f}!}9%M!}9%Lf^!}9&|!|u,GO2f{Q2^fzfyfxfwfv!sB,EO2!}N'!}AEOOf`Q2vf_!}9&H!}92!x|+F!x|5G!x|7G!x|8G!x|+H!w`+I!u?&!x|1!u{&!y#4!s>&!y&6!s@+!y,5!sA/S34!tN2!t</!u%7!y3&!t`,1`Q34!sE,!y66!u41!y6'G!}6/HO2S35!yF9!v~1H!v~7H!v~8H!v~+I!uV+J!t<&!v~5C!v~:C!v~<C!v~=!sA'S36!tN2!t</!u%7!v~-C!v~+6!sE,!v~:!u4+35!vt,I!vo9!}7'R!}7LF!#ix$B!}:%Q!}:%Pfb!}:%p+01A!|y,K!#CU%Q2^f~f}f|f{fz!sE,IO2!}U'!}HEOOfdQ2vfc!}@&L!#P&9p!vy%!y05K!y08K!y0+L!w`+M!u2&!y05F!y0:F!y0<F!y0=!sA'S37!tN2!t</!u%7!y0-F!y0+7!sE,!y0:F!}04K!}0/LO2S38!y=7!va'L!va8L!va+M!u9+N!sw&!va5G!va:G!va<G!va=!sA'S39!tN2!t</!u%7!va-G!va+9Q2S!vW7!u&+38!vM,MO!|_>V!|_LJ!#sY%!|_%U!|_%Tff!|_,E!|@,O!#r^'^p+01Cp!#I-&Ap+01@f~!sQ,MO2!}$'!|sE!#pB$vfg!|k&P!#;,2!xm$N!xm8O!xm+P!wE+Q!t{&!xm5J!xm:J!xm<J!xm=!sA'S3:!tN2!t</!u%7!xm-J!xm+:!sE,!|P:J!|P4O!|P/PO2S3;O!|N7!tL-P!vO+Q!u#+R!se&!vO5K!vO:K!vO<K!vO=!sA'S3<!tN2!t</!u%7!vO-K!vO+<!sE,!vO:!u4+3;!vE,QO!|F<Z!|FLN!|F%J!|F%Y!|F%Xfj!|F,I!{s,S!#B;%!|F&Gp!#H<&!sD$Dp!#JL$!sT'Q!sT%!|g0!|ZEOOflQ2vfk!|R&T!|R3!vn-R!xq+S!wI+T!s?$!xq7N!xq:N!xq<N!xq=!sA'S3=!tD$!tN+U!t</!xq5S!xq/N!xq+=!sE,!xq:N!|B4S!|B/TO2S3>O!|@5!uw-O!uw:O!uw<O!uw=!sA'S3?!um$!uw+V!t</!uw5T!uw/O!uw+?!sE,!uw:!u4+3>!um,UO!{h:^!{hLR!{h%N!{h%]!{h%\fn!{h,M!{:,W!#@s%!{h&Kp!#G$&Ip+01Hp!#I%$!sT'U!sT%!|13p!{|MOOfpQ2vfo!{t&X!#MO6!v?&Q!xM:R!xM<R!xM=!sA'S3@!tF$!xM+Y!sG,!xM7W!xM/R!xM+@!sE,!xM:R!{F4W!{F/XO2S3!#\r/!u`6S!u`<S!u`=!sA'S3!wZ$Y!u`+Z!sG,!u`7X!u`/S!u`+B!sE,!u`:S!{/+A!uV,Y!{,9b!{,LV!{,%R!{,%a!{,%`fr!{,,Q!zW,[!#?P%!{,&!#V<$p!#I&&Lp!#F~$!sT'Y!sT%!{N3p!{AYOOftQ2vfs!{9&\!#KH9!vL&U!xB<V!xB=!sA'S3!t`$\!xB+]!sG,!xB7[!xB/V!xB+C!sE,!xB:V!z|4[!z|/\O2S3D!zz1!u>+W!u>=!sA'S3!w&$]!u>+^!sG,!u>7\!u>/W!u>+E!sE,!u>:W!zZ+D!u4,]!zX7f!zXLZ!zX%V!zX%e!zX%dfv!zX,U!z&,_!z&%T!zX&Sp!#C\&Qp!$Bq'!sT,]!sT%!zy3p!zleOOfxQ2vfw!zd&`!#IA3!vP&Y!x+=Z!x++!tG$`!x++!sG-!x+7_!x+/Z!x++F!sE,!x+:Z!zD4_!zD/`O2S3G!zB0!u#1[!u#+!vR$a!u#+b!sG,!u#7`!u#/[!u#+H!sE,!u#:[!z,+G!tu,a!z'5j!z'L^!z'%Z!z'%i!z'%hfz!z',Y!yU,c!yU%X!z'&Wp+01Vp+01Up!#Dx&S!sT,a!sT%!zL3p!z?qOOf|Q2vf{!z7&d!#F~9!v`&]!wy&p!uE%!wv&d!sD,!wv7c!wv/^!wv'!sz+^!{9'!sT+!x,:^!z-4c!z-/dO2S3I!z+5!uM&!tQ,_!tQ4_!tQ1d!tQ<_!yX+I!tG,e!yV3n!yVLb!yV%^!yV%m!yV%lf~!yV,]!y$,!$Q>%\!yV&!sE$Zp+01Yp+01Xp!#A#$!sT'e!sT%!yw3p!yjwO!si$AQ2vp!#ap$!yb$h!#Mb=f!wW/a!wW4a!wW1f!wW<b!y&4g!y&/hO2S3J!s_7c!x8+J!sU,i!x6022!x6Lf!x6%b!x6$21!x6$20!v?$!x9,a!wc,k!wc%`!x9&_p+01!s0$]p+01\p!#><$!sT'i!sT%!xZ3p!xMw!x9%E!x9&D!x9&l!#zc5!vh'e!wI4k!wI/lO2S3K!w2&K!s>,m!w0/6!w0Lj!w0%f!w0%5!w0%4!u6$!w0,e!vZ,o!vZ%d!w0&cp+01bp+0!#8z%p!#;$$!sT'm!sT%!wQ3p!wDw!w0%I!w0&H!w0%20!w07p+01n!vs-20O2g01WS!|C$y!z2%2S3L!wM%!zz&=O2Q18!s9-f0O2Q2:f0p+023!{|&g01WnS3MQ1ZQ1Ig01XG!$]_$25g01YDS3Nf1O1O3Q2iQ1HO1O3O1g01ZHS3OQ1H!s%$!sa&Zb!sa&6Q3Nf2!$\/$[Q1Hf0O2O3i2A1bpB012AO2O2!$SX&B1apB112B!wC%CO3Q3Lg01[g!xo+!$L}L!s%DL!s%:!sA>!s%/jO1S3PO1O1S3Q!$Mk53R!s1,S!sF5!s$KS3TQ!$p4'O2S3Ug01]5!v//!sD'!v9~!v9&LQ3RO1S3V!u-E!s$AS3WO2S3Xg01^CQ29!#3<%1eQ1rO2S3YQ2:Q1r!$V8+3QO1S3ZO2S3[O2S3\O2S3]!s]$!#Nv'rQ2<O2S3^Q1yO3S3_Q29Q!{6&8Q1rQ1qO3O1S3`!t@02\!{s$Q2\Q3[O2O2S3a!t#02\!t#$!s|&b!sy,2\!sy+cO2S3dO2S3eO2S3fO2S3g!#5B%]Q3g!#58+>!#58J22!#58$n!#58$=!#58$<p!#KQ$!#58&m!#4b'27!|E%l!#58%kp+01jp+01ip+01hp+01g!sT,5!sT%fp+01ep+01dp!#5m:p!#5`b!#58$Q!#58%P!#58%8!#581!vG&9Q3_Q3f!vP,B!vPL6!vP$22!vP%!$Kr$2@!tV$!vP+21!uz,;!uz$20!vP&op+0!$6N$mp+01lp+01k!sT,9!vP%!vq3p!vdw!vP%U!vP&T!vP&<!vP3!vG%9Q3`Q3e!vP,F!vPL:!vP%6!vP%!$E<$2D!tV$!vP,5!uz,?!vP%4!vP%2!s\$!s8$!sm$0p+01o!sT,=!vP%!vq3p!vdw!vP%Y!vP&X!vP&!$FG2!vG&9Q3aQ3d!vP,J!vPL>!vP%:!vP%!$>H$2H!tV$!vP,9!uz,C!vP%8!vP&7p+026p+025p!#@?%23!sT,A!sT%!vq3p!vdw!vP%]!vP&\!vP&!$?M2!vG&9Q3bQ3c!vP,!$7\K2B!vP%>!vP%!$7_$2L!tV$!vP,=!uz,G!uz%<!vP&;p+02:p+029p+02!sd$7!sT,E!sT%!vq3p!vdw!vP%a!vP&`!vP&!$8d2!vG$g01_^!$ra12PO!tk$M!u-$p!|x']O5!%&7$!s8'2MO3g01a!uk$!w3%!s],f0!sU&;Q1X!s8$O!$x\>!sf&!$v7%2M!%,0$1bY!wp$!$yP&2Tp+02SQ1Up+02Q!sxAP!s}$!sx'!#o#$!tk%F!v=$f0O:!#D~$d8S3h!t7$!#JA$2FO1!#OB'!s3$!w`$2F!#@i$i!#e@$!#Ck%?!sE1!s@&3i!#AE-!#>?0!s|,!$[e/m!uR&!tC6!sG/g01ePS3j!sO,O1g01f]S3kQ1a!s\,!tl$jO1S3lO2O1!vn$gkS3!sm$M!t69!#Qk$!#Qq+!v51G!v5/G!s`+G!v5%n!v5:G!v5/n!v5BG!v59T!tC8!sG0!v0+GO1O1Q!v'/GO1Q!u{'Q!uv%N!sw9!ut/!#3H&U!#3HKI!#3H$E!z%%T!#3H$S!}]$!#3H+D!~r,N!~r%C!#3H%Bp+02Ap!#>J%2?p!#Be$!sT'L!sT%=p!#B=%!#3x8p!#3kg!#3H$h!#3H%!$1#%2O!#3H2!y40I!y4/I!vv+IO1O2!y1:!$-h-!sa+J!sE2!yGAJ!yG9W!ss8!sG0!yG+J!yG4J!yG5Q!sw9!|=1!uW4K!uW7K!sE2!uWAK!uW9X!ss8!sG0!uW+K!uW4K!uW5R!sw9!{v5Y!{vLM!{v%I!{v%X!{v%W!y|$!{v,H!{H,R!{H%G!{v&Fp!#9v-2Cp!#H3$!sT'P!sT%!|?3p!|2w!{v%l!{v&!$0K%2S!#XJ4!xm1M!xm7N!sE+N!xmFN!xm9[!ss8!sG0!xm+N!xm4N!xm5U!sw9!{D3!u;'O!sM+O!u;FO!u;9\!ss8!sG0!u;+O!u;4O!u;5V!sw9!{$3]!{$LQ!{$%M!{$%\!{$%[!y-$!{$,L!zR,V!zR%K!{$&Jp+02Ip!#HH%2Gp!#Lc$!sT'T!sT%!{I3p!{<w!{$$20!{$&!$/W%2W!{$6!xQ'Q!vc+Q!xQFR!xQ9_!sE/0!s0&!sG1!xQ+R!xQ4R!xQ5Y!sw9!zd-!tf1S!tf9`!sE/0!s0&!sG1!tf+S!tf4S!tf5Z!sw9!z71a!z7LU!z7%Q!z7%`!z7%_p!#dW$!z7'P!ya,Z!ya%O!z7&!#HW+Lp+02Kp!#PJ$!sT'X!sT%!zX3p!zKw!z7%4!z7%23!z7&[!$-U?2U!w|9!#?Q&V!w'+V!w|1c!w|,V!w|4V!w|5]!sw9O2O2g01iLS3op+02ap+02`p!wI'Up+01f!#LN&!s8$!#KO>!sd%!#KO&_!#LI%jg!#LI0fp+02e!#LI%c!#LI@b!s}$!sx'`!y;%!ti$Vp+023!#LI%!%9e$lRS3pQ1!ym$!$0W-1yQ1v!s;,!~Y&!sM'!sB1!~Y,!#8[,!s|+W!s|7W!s|4W!s|+W!s|5!|3,g!|3L[!|3%W!uv%f!|3%ep!#Wm$!|3'V!{],`!{]%U!|3&!#P[$p+02!#5F$p!|a1^!|a&p!|^;p!|Qm!|3%:!|3&9!|3&a!#7D4!w:+Y!w:7Z!w:4Z!w:+Z!w:7!se1[!se4[!se+[!#8R4!ww'k!wwL_!ww%[!ww%j!ww%ip!#Y<$!ww'Z!wI,d!wI%Y!ww&Xp!#Dn%!{M%!|8$T!sT,b!sT%!x@3p!x3w!ww%>!ww&=!ww&e!#<=5!v{']!v{4^!v{+^!v{3g01mmS3q!w$&!$'#K2!$'#$2!$'#$2!$'#$2l!u%$!w$,!$'&+2!$'&$2!$'&%!wG&p+02Yp!w7+!sT,!$'&$!wD/p!w7|!w$%!$'&%2!$'&%2!$'&,g01o!t:$np!wb0gp!#6L,!te$`O1Q1P!zo,o!vmL!%Ri$2_!vm%n!vm%m!t9$f0O6i2C3ms'pB01!u+%hQ27Q!#;I$dp!#:O,a!sn%]p!w2Cp!v}~!v}0p!#44/!u$$9p!#=P%!#U[$!#bC2g0211S3rQ!%`2&3s!$M7%!#t~$t!{U'gO2!s?'=!#{|&S3u!s/'v!sN&!s\%wg021YS3xg0225S3y!t,%f1O3pB0000i2D2Ha!w%$DS3zQ3wQ3x!si'=O2S3{!%Qg'!sI$|f1g022YS3}g0233S3~g023YS40!tE'O2Q3teS41O1S42Q3uQ1sg024:S43O1Q16Q43O1g024fS44!%iO%25DS45!s3+bS46g026FS47!s;'71S48Q1NQ1Ng027PS49g0280S4:Q!sL&Q!sG'Q!sB%TS4;Q18g029?S4<Q18Q1yO2S4=g029bS4>Q!s<%27O2S4?O4g02:IS4@O7Q!s}9Q!sx$Q4?Q4>g02:iS4A!s7$!sn%<O2S4BQ1EO3S4CO4Q4@O7O7g02;L!su,9O2S4Dg02;nf0f2Q!vk$<`S4Eg02=@S4FO2Q1ZQ!s6%`f0f2O2Q4FO3dg02>L!u?%f1O3O4S4Gi2E4__ffpB212Ei2F8__varmap!s8$Fi2G5__wit!s5$GQ2!$YR&27!yd%27!x\$O2f0i2H7__arith!sT$Hi2I6__sat1!s6$Ii2J!s6%0!s6$J!s<%Q3sQ3vQ3zQ3|Q!xd'Q!x_/Q!xZ&Q!xU&Q46!v~9!w=@=Q!wz,8O2S4H!w&&!s^BH!s^$!wW,Q4DQ4G!vO%!vC%!v:48!v:&8!v:+!v/%!ug%!us/S4IQ3}!yt,Jp!#mb&!wu$kS4K!#5V&29Q3UQ3XO2S4Lg02@>S4M!$$E'4N!~E'rO2S4OQ3w!s7&3^O2S4P!%\+-S4QQ!#37$3ZO2S4RQ!#3+'3Z!#3+'3[!#3+'4S!s/'T!~G&!~o%3Z!~o,!~i&4U!~i03[O2S4V!~i04W!tL&2nO2S4X!tL,2n!#4R+o!tL,Y!s/'Z!tL02n!tL5[!#470oO2S4\!tL1]Q4!#k,&fO!$Sm&!vZ%!s;'!s8,xO2S4^!s4'!#Lv&h!s^&!tq'!s+%Q4Mp!#>T$l!sg'!s6$!st+2lO2S4_!st+p+030!s<$!so4!t7&i!#N/'!to-i!to$!sn-!s>&k!sS&!ss2!|n0M!tB%!uk,!s6$O2Q!u[-p+032!uq&`!ss1g02@oS4ap+03!vY&!$/I+x!$-b$4bO1S4c!s<%!sr&ag02APS4dQ1xg02AmS4e!t5,O2Q4`O2O3!t3+BJS4f!sG,!$a$&!ta$g!#GF,!tz$3!s?&h!sO%4h!wb0g02C1S4i!sP,!st$x!}$&j!}n'x!st&4!st&!$>|%4k!sO$!st/XS4l!sP,Q4b!uw&!uI%5!$ZW+!sY+D>S4m!sC-!sY+!tA%6!s<$!s0$!s[/dS4ng02E@S4o!sM,S4peQ4pQ4!#[W%33!y:'!$2x+l!wP&qO1S4r!t:'!sT$4O1Q1aQ4dQ2lQ4e!s<-!yQ%!ye+!s:-!tc'Q4f!sB2!}c'!{?$s!w_/!sO&5!sO&S4t!wd&t!zb0Q4i!sP2Q2:!u7&2S4u!wd&2l!sy,6!sy+!%[#%4v!wi0Q4l!sP2Q4q!wi+!sA&7!sk+w!wq-Q4m!sF2!sa,!tN+8!sa+x!s8,!sh,nQ4o!sP4yeQ4yQ!|F%?!t#&r!|0,@!wY/!s7%!wT+!s5/!wO-!s=,Q!w?1p+03A!tE&z!w:&z!w:3!sK,Q!w&1p+03B!sd&!%Ua$Q4{!v}3!sK,!vx/p+03C!s<%!vp0!s>-!vk-p+03D!s<$!s0$!v^1!sC,S4|eQ4|!{T,>!#7Y&!#3h&!s>&?!{>+1x!xU,?!#7O'!x-,!s:,!{>5!sB'Q!#3l0!sD&@!sD&S4}!vw&}!#3q/!{3,!sP'Q!#3f0!sD&A!sn+~!w%&~!{$:!sP'!#3k-!sA&!%<_/!z}3B!s^4!tK+!%9?+!s5'!zz8!sM'S50eQ50!wG$!#?R%51!#3q,<!#3q$52O1!t8'r!{4'<!t|$!s\'3O2Q3^!w<,S54!w?$!sF'5Q3tQ29Q4PQ2:Q3^!#J1%S5!%v$%S57!w#$!sV'8!zs$!tN$2!{%'<!t0$Q1`Q!$Bf$!vq+S59!vt$!sc':Q5!&3=%Q53!va-S5;!vd$!sN'<!sN,3^Q1r!sN,=!vM'!sQ'>eS5?Q5>f4Q41O1S5@Q56f;Q3}Q3~Q!#LT$!zJ&4geS5AO1S5B!y}6!%&|&S5C!y}%5!%MO$O2fB!st0!#3&%4seS5DO1S5E!~g3S!|S%5F!so&F!sZ&fIQ!sX%G!tN6!#u2&S5H!s]&H!s]'PQ!u,%I!t75!u$%J!sX&J!u$'5Q3xQ3wfVf0f1O2pB012BS5KQ3wQ3{!$N/$S5LfW!vS&MQ3uf8!s[&^!s[1NQ3wQ4\!s['Of_!s[&PQ4Yf;!s[&c!s[1Q!s[$V!s['Rfd!s[&SQ4Sp-0!s%%!zw$!s%8pQ43g02FQS5Tg02G=S5U!#P$$GfS5V!s1%HOS5WQ!s%@g02HnS5XO!tK$YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO2Q!tC$Q!t>$Q5aO2S5c!s:1`O2S5d!s4'XO2S5eO3!#iL$2IMS5fO2S5g!uG%Q!s/,T!sm'!sv+d!t#1_O2S5hQ!st'Q!so%i!sf'i!#Nm&!sE%O3!#TV,J9S5j!sk$j!vF%JWS5kQ18f4O2f2!s=%Q!s8%6O2S5lf5!s;08O2S5mf8!#Oi&O4O4O4f1!sK&!s<&f3Q!t5-!sa&7O2S5n!sa/!sm3Q!#V5+K5S5o!#Ol86!#Uy9KYS5p!sB7f:O6!#Pb?g02L=S5q!yu$!&;i%2S5rg02L`S5s!#Q\%3WO2!#Q++2iQ1NO1Q!tu;!t>AMGS5t!v:$!tD%?O2S5u!s4&2BO2S5vO3S5wQ5sQ5r!#Rx&!tC^!u;&!$&W%O2!t#$v!t#Ig02MjS5x!wWN!tZG2tO2S5y!tX$u!#USG!v-%!u@,!$WdE!$Yd>S5z!xA/!u@]!$YaSL!s%R>Q1dO1S5{!uC=!s$IS5|O2S5}!w;0S5~Q!|J:;O6!{UH!vY]eO2S60!t^$!{r%LQ2`!}8$61!tn'62!tn;<O6!tlE!zx;!z%@!}U/{O2S63!zu'DO2S64O3!u&,2!u;$5!{&I!t#$65!uv'~O2S66O3S67!sw$!sE%!t;+2O2S68O3!ze+S69!~fa=Q4>Q!t{,!srf3!srg!w7&!w=/!&O>%2S6:!vL'gO2S6;O3!}/,5{O1S6<O2S6=O3S6>!ya-@O2S6?!y\+@!togrQ60!xj%6:!t$+A!t$+!#d:\!}E,6B!tXBu!#d2/S6CO7O8!s$5!#dI:i2K4__x1pB012Ki2L4__x!#C#$Li2M4__x3!s4$Mi2N4__x4!s4$Ni2O4__x5!s4$Oi2P4__x6!s4$Pi2Q4__x7!s4$Qi2R4__x8!s4$Ri2S4__p!t>%Si2T4__p!t>%Ti2U4__p!t>%U!#D-D29f8Q1`f1!#<~$!#xy%f1f8O2f!s6'!#;'$f9O2Q2r!#GA%2tf3!sU+3f:O2Q5!&'E'1`Q5|f3O2f<!s9-1ef:O2f>!sm%!s`%9!~^&D!sh$!s:%:!$z3&f9!}g&E!sl%:Q1yf;O2S6FQ6F!sT%!sW&gO2Q6<O2f;!sm/e!s7&!#i2&!t3$2:f:!#i0%!#L[$!s+\12K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$Uf0Q3\!u<'Rp+03ZO!$2/%3!$%n3Q3U!sA,Q1r!sX&YO1p+03^p+03`p+03_!$nq-!s{'fhfxf|p!%,j&X!#vg&!#w$$Hp!#zm&oOE!#oB&V7__sat4!#oC$Vi2W!s7&!#l[$Wi2X2z!#op$Xi2Y!sC%39!s7$Yi2Z!s7&8!s7$Z!sN'[!s=&4!s7$[i2\!s7&3!s7$\!sN']2H!tG%]i2^2H7!s2$^i2_3H1!sQ%_i2`3H1!t?%`i2a3H25!s3$a!x]+!#Q#+!yT&!#Q6'!xm%ei2b3H2!sj%bi2c3H2!u#%ci2d3H2!tF%di2e3H26!s3$e!t2%i2f3H2!u=%fi2g3H2!tf%gi2h3H22!s3$hi2i3H2!uA%ii2j3H2!v^%j!u-'k3H1!tB%ki2l3H1!tB%li2m3H1!tB%mi2n3H1!uU%ni2o3H1!tI%o!s+$_i2p3H1!tB%pi2q3H1!tB%qi2r3H1!tB%ri2s2H!ud%si2t2H!tG%!#uT$^i2u2H!t?%ui2v2H!t>%vi2w2H!t=%wi2x2H!u_%xi2y2H!tB%y!s+$]i2z2H!t:%zi2{!xI&!sI%{!s+$!xO%[i2|!sC&!t2%|i2}!s7&!tO%}i2~!s7&!v-%~!s+$!y^%Y!s+$W!s+$Vi30!zW&!t6$30i311H!s1$1Q1JQ2GQ!&\3$2IQ!&[{02iQ!%1c%2iO4Q!&[s%2jf1O3Q!&[n&2kf2!&YV'3O2Q1_f4O1!&Y]%5p+02l!su&m!%~e$4Q!$%T$nf6!sF%dp!$;,&^p!$&F5O:!&`c%!%h3%2mQ22O2Q23!zn%2hO1!$'f+lO4!&a<'!#aR%2iO1Q!&`r0!tN$!&b6+Q2!%mO+2l!&b4;9!$Gl+jO1!%2Y%!&ar2p!#q@$!&au2!&Z|%!%`u%30!u:&!&ak+;!sb&lO1Q1~O4g02NNS6!%%<%3;!$/Q-3<!$/QJ30!$-a$l!x&$3;O8p+03:p+02Mf0O!#<;$!%2;%!u9'rO2S6!$Tn%!x%%34!#A@%I!x}&!$/R%hp!$1O'!sU'!uT$2!#:5%JO2!s>3bO2S6KO!&Z<+31O!&Z</2!&O0%d!s;&2FO2S6Lp!$C1/!tL$]!t&3!&Z&%!$y]%Q2hQ6!$\y%!s6+KO1!u9%!$1NP!$4d$NQ!zj%MQ2jf!$ud,g02O\!$C}/3<!wz&Up+039O!$C}>3!wY$7!$C}%36O3S6Mp+035f<!}N36!t'$4O4S6N!}G+If:f9g02Q@!sR$Ig02Qa!t]$Q!&c9?3!tL%!tG'7O3S6OQ1fg02SJS6P!tB%f0O3S6QQ1ng02SgS6R!s>/SQ6QO2O6i322ivpB0132S6TQ!tm$g02TDS6Ug02T^S6VQ2RQ6MQ1fQ!t''Q6NO3S6WQ1nQ!t#'!s:$Q6WO2S6XO5Q2rQ3O!u1$;Q29!&sP%0Q6O!$b\+uf0O1!s{,!#4u035!z{&Y!s3$O4S6ZO3S6!%Pz%1aQ6[!tN1ZO3Q6!%&k$6\!$=o$!t/$1vf0O!$GS%!#b?%AO2Q!uO,!#??'!#nE$1nQ6Wg02V!%wv$!s;%6XO2O5O2Q6U!u5'f!ud$!t['W!sI$Q2o!tO%]!uw&!xI$!uw&2If0Q2R!uw+6QQ!uE'6\Q6S!to,32O2!v]$!uP$!s/5!vo'g02WZg02Y6f2O1f1f0O3!yQ?;p+03:!yQ'9O3!tZ'f!wN=7!wN&^!z+%4S6_O3S6`!uq,`!wN1_O3Q6`!#HD$a!tb$!wA&i332fn!uV$3O2i342FA!s4$4O2i353cls!s5$5!w>%!$/j'4LQ4NQ4QQ4RQ4TQ4UQ4WQ4XQ4ZQ4[Q!$+H,33O!$+H433!$&W$!$+=235O!$+=<3;!#ui%!$&K&;O!$'B/p+03=!#wE/!sd+!t+&!#zd'!tY/6!$+204xO2S6a!sg0!$'~4=!uI-!s6$O!$'~3?!#l6$6b!t\3ap+03>!#s[%!$'c,?!#vt-!sh,O2Q6b!#zO3!sB%Q!$'I4!&D,$S6cO2S6dQ2:Q6c!vq0!#zR%!&DU%!$'<4A!sg&!&~s%6e!#zR6!sK%!$'72B!v4&!#zR2B!sT2!t7%!#qA$!s0$!#zR4!sC%S6feQ6f!#zR+@!$#3'!$&j0AO!$&j6AO!$&j4!s:,!#zR4!sB'Q!$&_7B!#r'&6!$CF%6g!z+0!#zR+!sP'Q!$&T7C!sn+h!w%&h!#zR9CO!$&T;D!{1+!#zR5DO!$&Q;E!s^+!s5'!#zR7!sM'S6ieQ6i!zs&L!wB1p+03M!$&N2M!w8,!s5/!z}2M!w-7p+03N!tE&j!w%&j!w%3!sK,!$&N5O!sd&!$38%6k!zz7O!vr4p+03P!vm6!s>-!$&N1Q!s<$!s0$!zz5!sC%S6leQ6l!zz,!%~%'!$&N1LO!$&N6LO!$&N4!s:,!zz5!sB'!$&N8M!sD&S6m!vw&m!~s3!sP2!$&N8N!sn+!$<:%6n!zz:!sP'!$&N5!%x>/!zz3OO!$&N;P!tK+o!s8,!z}8!sP,peQ6pQ51Q54Q55Q57Q58Q59Q5:Q5;Q5<Q5=Q5?Q5>Q5@Q56Q!$#,7X!su+q!v\&q!wb'!#~g4`!xl&r!sQ&r!{w'!#~`7[!|w+s!sV&s!sV&S6tQ!#~\4`!tW&u!sT&u!tW&!#~\$5KQ5LQ!#~8,5NQ5OQ!#}l,5QQ5RQ!#}H0!s%2!#?P&!s%>!#{61!#z|$YO2S6v!s:1WQ5X!#g-$wQ5eO3S6x!#{>&6y!sn&!s/~!s/J!#|d0!s$;!$Ls'!#{h-!#{~&2!#{~59O2S6zf;!s5&;O2S6{O4f5!#|'-f!sv15nf4!sk0:O2S6|f;!sZ03!tL26Q5m!#|x0!#p_;!#xu:ZRS6}!#iwU!#oR$!{$$~g02[6S70Q4=!#o[&6S71!#k$+!#j9?rQ70!#kq$g02[]S72Q18Q6~Q!#}v+LQ1!#vF$2O3!s=&3PO2S73!#pu+8S74!#uK|3TO2S75!#{@0!#u89=O6S76!#pkg6!ue'1jO2S77O3S78!tS1!#vHY!v$V!#~7%!#xB'e!~@$79!#o;&7:!v0;>O6S7;!#}GY!#{A$!t5-<!t5;?O6S7=!#{Dz!#{9-2a!$#m'S7>!t^;@O6S7?!#{4~!#{4%MO2S7@Q!#{%1`O2S7A!#{%M7AQ66O3S7B!#zv+7@Q!#zk/!z-q!vW:AO6S7C!u%A!ts%!$'TX!%]WDS7DO2S7E!xS+F!z|a!wM'S7G!uk;BO6S7H!$3qb!#z9%!t?-I!wy~!wy,CO6S7J!y|H@!w|'lO2S7KO3S7L!vC$E!y|,!w1^@!#7EADO6S7M!w-k@!#7-I!#;JB5sQ!$h[%BQ1=Q2mO1O3S7N!t,g73Q!#=3-S7O!sua!wt%8!tig!$+'%!$;6g!#5i%uQ60O3S7P!$'x/!$'u_!sr$g02\@S7Q!ww&6;O3S7R!#6]NRQ!sd+7RO3!#7S$!xQ+!$+@8!$+JDpB012K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$Ri364__x9pB0136i375__x10!s5$7i38!s5$1!s5$!$+<$S!s+$T!s+$Ui394__p4!sF$9i3:4__p5!s4$:i3;4__p6!s4$;i3<4__p7!s4$<i3=4__p!sx$3=!#KJ\4qg02\cS7!$j/&7T!#P>$f2!#W9'f;O2f8!#S4,!#Mc$3Tf1O2S7Uf<!#`R%af6f7!$,\%!$,M-<O2f?O!$,>,<O2S7Vf!&{f'1`Q1e!sM$BO!$,A,!$8y$!$+O,;!$,>'8!&$H,rQ29fE!sI&<!$8_$7WQ7!&r['7VfF!s2%:Q1yf=!s[+I!s~,lO2!sX$S7X!tx/;O2S7YfJ!se-!ud%f;!''D$!vK%BQ1y!'_N&f?!st%1af@fA!#Vy$!$-v&?!$-v,>!uM+>!$-v$@!v',!sP$eO2Q1nf@!#ht$7Z!so+7Z!s>%7Z!te%oO!$/@d!s+A!$/^S36!s+$7!s+$8!$/p4!s>$9!s+$:!s+$;!s+$<!s+$=!%Ch&p+03k!&^f%oO!#gO,k!vs,Rp+03fO!&<m&!sM+!s@,O2!$1+2gO!$1+&g!#HC$[!$1//1`Q7[Q5zO2Q3X!#]o%m!#]o%!sf+1r!#VJ%!s@%S7\!tZ/vp+03eO1!%0Q$3e!$1k$kp+03l!s[%!t?+fPfhfvp!&$]&ep!%GA&=p!%&-&M!#x`']p!%=?%34p!#o\&<ORpB!$w5'V!$&J,X!$&\,Z!s8-[!s+$\!s8-]!s+$^!s+$_!s+$`!s+$a!zP'f!#pB%^!zL&]!zL,]!sA+7]!zO-!$0F$b!s+$c!s+$d!s+$!$0^%!s+$!$}>$g!s+$!$3a$i!s+$j!tQ-k!s+$l!s+$m!s+$n!s+$!$/p%!s+$!$}t$q!s+$r!s+$s!s+$!$/O%!s+$u!s+$v!s+$w!s+$x!s+$!$/1%!s+$z!s+$!$-x/!s+$|!s+$}!s+$!$-W;pB2130!s+$1Q6]eO!$WQ$]@Q2IQ6TO2O6O=!'a{2!#}/46Mf<O7g02]a!sP-!'^B$p+03=!s\,p!$%q%3!#}M,f=Q6Hp+0!%46$ip!$%L'!$$'/3!$%G$7^O2S7_!sA3bO2S7`O!$%J,2!s3'g02_@O2Q!$%7$!%EG1^!so3!$%747^!$%707`!$%7&!%3dZQ!#|6$!{v$0p+02op!%9B&M!&0a$!%3n$f9f7!#vyW4!#c>&7a!#3a/4!#v|96O!#v|6S7b!#uL%<!#37%c!#4~+<O!#w&3>!#ky/!sj'd!te,!$rP'7e!te07O!$|<7!yr$!sV%f!s|3g!#wB5!#vY$S7h!tt,>!ue%6d!sd1!#o>&!#wQ%7j!#w6/@!#w62@!#fs&6c!$jZ,7k!$rb'!sl%l!#kI/6e!#<n$6e!vy0S7m!$r['!s]%n!#w25!#v7$S7!#8j%7o!$jh07p!$ra'!sN%q!#w82!'7N,!sZ'r!$rg'!sZ%s!#w>2!'4,$p!$rj-S7t!$rm-!s_%ueS7vQ7u!#oH+!#v>&S7w!#wG2BO!#wG6B!#wG+6g!vr/x!#o?+!#vu'7y!#s6/6!%#K%6h!z-0S7z!#o3+!#vi'7{!#w28!#v$&S7!'IH$Q7|!w%2}!#o9+!sS,~!#w85E!#w84S8!#o?,!#vQ'81!#w>5F!#w>0F!#o?+S82!#oB/!sP'S83eS84Q83!{+&!#vR$S85!#wG/N!#wG2N!w8+j!w8-86!{+&!#w#%87!w31k!w3&k!w3188!{+&!#vx%89!#w<5!#vA$S8!$MM%8:!w%18;!{+&!sN'<!#wB2Q!vw5=!{+&!#vj%8>!#wH2R!s?$!s0$!s\,?!{+,!sF%S8@eS8AQ8@!{+,!#vH&S8B!#wQ2MO!#wQ6!#v1&O2Q6m!vr/C!{+,!#w#'8D!~}1nO2S8E!vz$n!#3$08F!{/,N!se+G!#w?8!#v5&S8!'6y$Q8H!w+2I!{/,!sS,J!#wE5!#v;&!w60K!{/,!#v['8L!#wK5Q!sd+!s5'!sk,M!{/0!sP'S8NeS8OQ8N!#wNbY!sx+P!zm%8P!vq&S8Q!#wQ5a!xr&R!sT&!y&%O2S8S!#wT8\!}2+T!sY&T!sY+U!#wT5a!t]&V!sT&V!t]+W!#wWU!#R[&!%B21!#s4-!t&$Xf!%BG'O4S8Y!#rrB!#XAD!#Z7+S8Z!#Y8'8Z!#W3H!u-'`Q1af0!#PA$!%=/&af1!s7%!#>o-!#Ns'f0p!#K90p+03=O!$O<$!#JTx1`Q1fp+03^!#J#~!#J#~!#J#j!#EHM7aQ7bQ7cQ7dQ7eQ!#Bu17hQ7iQ7jQ7kQ7lQ7mQ7nQ7pQ7qQ7rQ7sQ7tQ!#?0$7wQ7xQ7yQ7zQ7{Q7}Q7~Q80Q81Q82Q!#;3$85Q86Q87Q88Q89Q8;Q8<Q8=Q8>Q8?Q!#7r$8BQ8CQ8DQ8FQ8GQ8IQ8JQ8KQ8LQ8MQ!#3rU!#3E$!~u%!~H%!}xo!}Yb!$j^/uQ6;O3Q6=!#ra%!#e$3!sqAuQ5s!#b|%7R!sl$!#bt&!~IT!~L&!#[}'!~Q%f1Q1nQ1nf2!sA,!~Y=n!~^$p+03<!~T~a!&Wv$3^!ti%p!$bz$gO2S8[!to&!~i~!~i~!~ik!v=%4Q1nQ6YQ1h!v0$Q4aQ6Y!#By$!#Id+!v\$6!v\&\!#Ij/8\!#EQ&1w!s3,!$7#+f!s;'!$Av26^!#<d%]!#<6%]!sb&!s`'i!sI'!#I\3!t]$!$sD%8!sm'!&s\%8_!$9r3!sI&!#IU0!sj$9!sj&!$7E$!$9q1!s<'!#IN/!s]$!$l^$S8!#?Q$Q8a!s],eQ!s<'!sW/;!{}%!s>'!#El'!%G$+!#Mo07!#Mo/wO!$>,,!#Sn&!$>,6!%G<+!w1$6aQ2:Q4x!vv4!sT%8!sT+!v}-7f!#MI%f!$=Y9!#Tf&!#MC5:!#MC4!#E7+:!s^4!uI+;!#M=0;!$=V-e!sJ4!s_-<!s;-!#8HA3Q!%>a%!wD-!%BI'!#J/1D!#J/7D!#J/+!#Px/1!$BZ9!sB'!$BZ8E!#FT'b!{e&b!sp&!wm3!sP'!#JA8!'Pl&S8!&u<%8c!x#:!'Q>'!#J;4!'Mv/!x#3G!s^4!tK+HO!#J5/H!x#7!sJ,!s_-I!s;-!#RF$O!wP1p+03P!#ZI2P!wF,!s5/!wA-!s=,!$Rc5Q!vG&d!w7&d!w73!sK,!#ZT5R!sd&!$R`%8!$R`7R!w$4p!%B['Q!$Jd3S!vv4p+03T!s<$!s0$!vl-!s@,!sP,U!vb2X!#3R0p+03Y!#V#2!#8%$!vb+Y!#3R4!s=,!$NH5Z!s?$S8f!vb&f!#3b2!sK,!#V25[!sd&!&v{%8g!vb7[!#3e3p+03\!#3`5!s>-!#U~1!#9A$!s0$!vb2]!#3L,p+03!#8i%18f5Q5DO1!ug+!&ol'!uX&f=Q5A!sF/!%gl$f8!y\&fE!sF2@!sF%!#b>&fMQ41!sF/!%I3$fH!%M^%fU!tN2!#RL$fP!tN']!sF2X!sF%X!x?'!#IP0!#IJ9!%l;45@Q4Yf7!tk%!$Iv3Q1!#}IB1p!%HO$`[S8hQ!%HJ&aGS8i!s1%b0!s-&Q!%1u&8j!$J$,bO1S8k!$CB$!%Fg3!sj$Q!sV,[O2S8lO3S8m!$HM%!tB'!sx,8kO1S8n!%Hb'!sj,c!t2,!sS%\O2S8oQ6w!ss&5TQ6xQ5f!{x$2S8p!$J,%!s/]!$Jc8!$JS7!s+/6zf7!%G?,4!s2-!$Jr'm!%HZ'!$Ig&;Q6{!%HP1!$K\6;Q6|O4!$J[-f3Q5l!$JGF!$0,W5!#Ky0!$F{F!s=:!$JTJ6?!$JT'Q!$JO43P!$JJ/1BO2S8q!#M&-!$DNu4=Q!%BA/8r!#NrC4>Q6~!$2]'!vQ~!vE$Q!vW&6;O3!v\=LQ1|!v\'u!vQO!$5WE7!t3'AO2S8sO3S8t!$8NO!%A@D!$@[P7;!y}B7!$@#l!%B_+!$KjH!u@R?!wHG63Q7KO3S8u!uNn!%D;'7C!$B4c8q!$@9/!sra!u[$8t!yrK!%D[C!%C{-!~8B!$BN/8v!$=j~012RpB013!$<f$!$<^$!$=P5!s>$!$>4$:!#>BS29Q7Uf;O2Q!$<^'5!$<^+<O2f:!$<^31y!#iN$wQ2:f2!#@S&!sf'Q1nf!$zn$!sn,=O2S8xf4!sq-!#h;$9f:O2f5O!$<Z&6D!$=Z&7WQ!%BZ&rQ29fB!sX&=!$<E$8y!$<E,!$;h$=O2fC!sX-EQ!$<0&7Y!$<e%!uW%@Q1yO3S8z!sy,lO2S8{Q1af>f?!sQ%!#^q&<!#^q,=!s?'f<!#jD$=!s{+<!#F_,!s+h!$;0~:!$:v-n!$:v6n!uy,Rp+03iO!$:v:!&%j$3XfBfefA!sU/vp+03hO!$9q&h!#mE$np+040p+03o!$9q,df:fGf;fjfyp!%DK&@!$0n'dp+037p+03>p+03?OL!|]$H!#^q,!#_'$!#_=$!#_IF!#aq$!#_y$!#`E$!#`i$!#a5$!#aY$ai3>2r4pB213>i3?2q!s2%?!sD$!#bU;i3@2r3!sP$@i3A2q!s2%A!sD$!#bm;i3B2r!%?/$Bi3C2q!s2%C!sD$!#c,;i3D2r1!sP$Di3E2q!s2%!#3{$!#cE;i3F2r!#b'$Fi3G2q!s2%!#4_$!#c];i3H1!sg$3Hi3I1!sx$3!&63$!#cs9!#nt~!#nt~!#nt~!#nt~!#nt_u!#yO1|!#;[I!#D1$!$R_$!#oT&~O3Q4>!st,!#nlQ!%sn$S8}Q2:Q1aQ1nf1!#e^+!#z::Q1ip+046!#3n+3;O!#nd~!tk%8!#XE%!tL$!$I>$!#n\~!#n\~!#n\gg02boS8~!x9$r!s+$!,4\'Q1p!s7$!,4R%f0Q!,4G,Q1tp!&,^$O3i3J1zpB013Jp+02?g02cMS90Q1EQ6HO2S91g02d7S92Q1r!#3l~!#3l~!#3l~!#3lg!$-Y2kQ18!}Q$93!#Vov!$qA%!#Sq'94!#SqF!$e6-!$4O$!#T%4!t\:8rQ!%eI$!#4M@S95Q!%CY%`Q1ef0O2S96!#bB$!'J:$!#GA+!v<$7Q2:f1!%`y2!sp$!{[$r!&j/$!%WF$!$S5{4OQ2!'ME$!tV$S99!#4G~!#4G~!#4GgO2S9:O6Q!#4I$7^!#9b&Q8\O!%II$J!#3O~!#3O~!#3O~!#3Ob!$g:\!s%&!#ei$h!#g;3!#hW'!s%$8nO1S9;O1S9<O1S9=O2O3S9>!#g^/9<O2S9?!#gr0]!#h?+m!&0['O3S9@!%5&'g02eH!s-%f1!tc$xO2!%4p$9A!#i=29=O!z&$B!s?&!tR+!tG,!uC;^!u'%C!sE'o!t&1ZO2Q6vO3S9D!#he1!#ip$S9E!vM,!u5-Q!ts+!tc5!v7&;!u{+!tL58lQ!t?<F!t?&!s/,E!s/4!sJ~!%7S_!#k%67!#;'%<O2!#l,:!#lV$|f=!sQ&=!sQ$!%7l?mf=!s^'{f=!%7bA6z!%7bH!%5-D!#^-:!%8#[1xO2S9G!#^E/O6!#^|N!#hk-9G!#g^&}O2O3Q8s!#l9~!#o7'!$y2+7=!$|pb8!$z'8!#fyh:Q7?!#fA<7<!#eoJ!sf:>Q7H!u&]!#OzD5u!%4$'!%3uI!%3g-5uQ68O3S9H!#CT4!v}iJQ!%1t>7GQ!%+|H!%0W~!%0W,E!&@JA!vU,7KO3S9I!#lx/S9J!ua=!&8C<F!&8CI!#ku?s!#liO6B!w7D!%-e`!v8&!%-eg!$Hy-!#w$&!$Hy<!t0]6:!&3r+?!s}3!udAH!ud$!%-N&!#no:!#nw~!#nw$i3K5__x1!#H8$Ki3L!s5$3!s5$!sz%!#o=<B013;!s+$<!s+$=!#E'b!%,408xf9!$5`-bQ!%,]&!sL/4dQ1xf=!%,Z:4!%,3%!#m7$7f8!#o@+!sJ%2tf>!%,0&!#ns&>O2S9K!#nv&!#Pn&>O2fEO!%,W,6!%,W$!#n>%8y!s:&!%,P0H!sS&>!#kp$!#p-+9KfI!s2%:Q1y!%/$$!sX$L!sX&9!%,M+!tk/9O2fM!s9$8zQ6F!v&&DQ!%,9&!#p@$AfB!#p@0A!#p@,!v/,A!#p@$B!s7+!,'4$Q1n!sW&!#S/,!s+}!#pde3!sh$3!sh%!%+zYl!#q&6lO2S9!wY&!#pV%g!#q,;g!%+}6hO!%+}&h!#KI$M!%+}29M!%+}1!&uj%!s3%l!$?=%!ss+!%,2'!sM%S9N!tg/w!sZ/vp!%,I&u!s0&p!$`z4n!sX$fPf\fhfwp!+-}&fp!'F<&>p!'0N&Np!$|V&Vp!'B`%35p!%#X&=OUpB!$ak~!wn%]!%$+$9OQ8[!$V3~!$V3~!$V3j!#eS$7_O2Q92Q7^!#Xz~!#Xz~!#Xz~!#XzhQ1!#eQ4!#eGD!#E<g3O6S9PQ!#D\?!s`94O6S9Q!#BYG!%FX,7S9R!#D@M!#O[V!$<n$!#Je'S9S!#AhC!'2v0!#ANI!#@L&!x1+!#<R$!+6J$af0!$,<$9T!#<U+f!#79$T!%9^%O2S9U!#=:%1!#gy,Q1af!&7^%9!$t$%9V!&I}8!#:}&!#:5%!#9i$5|p!#9T$Q9Lp!%=N%!#6]$VO!&@S$!%<_~1yQ9O!u+&O!&F<&!sH$!#hU~!#hU~!#hUc!#hR'!#uu$9!#GN$!#hK~!#hK~!#hK~!#hKf!#6LX!#3p994Q9P!#N:,94!~zJ!~q&9Q96!${s'e!&ud$!}r3!&Sc%!#s&%!$$O~3Y!#@a~!#@a~!#@ai1Q!#rp,!}D%!'%w&f0!+Bc%!}S%fd!sT'p+02@!-+M,F!s%N!-&m+3Op+03NfA!-&m43PfBQ1UfAO!&Es?L!-$e$3C!+2l13N!&>9$KO3!&>D&JO3f@O7Q1ZQ2OQ2PfBO!-&c%3!'tt$!&P3$BO!-&c&C!s\$!$o%%K!#N]$4Q!-&^%!&F:AP!tf&G!tf3R!t[%O!tf,N!-&M&3!-'o$fTfD!wU&FQ6H!vP$TQ1OfH!&Ml>p+03EQ!-%m03TQ!-%h&3I!tW3TO4S9W!-%k%Gp!&M;$ZQ2[Q!&Ms1N!$rL$9!'l,$3CQ!-%J63!-+>%9YO2!s>3bO2S9ZO2!-$S+!-#6$!sN3!%J}49Y!%J}09Z!%J}%3!s'$!uO$!%JC+np+02mf:f9f8f7!&M&$h!%JR$gQ2jfF!'^f-pB012AQ3!&3c%!wt%!-/C23!-/C$3PO3S9[p!zo'E!#>u%!'kP'3E!xz?QQ9[!x['!xf$g02fZ!{T,!sb?R!th&IQ9W!sr$!yN,PO3Q9XfVfFQ9Y!&Vm'3GO!&Vm+3KO4S9\p+03Ff1fNf0!%MIW!%=>'9]!#T,/M!%MI08H!#Bi0S9^!%KD%U!#S?%_!#U>+UO!%M:3W!$Lt%!sj1`!tV,P!$uF%S9!%Ny0P!%M:9!'xl&!sy3b!%M75W!uX&!%O,,WO!&EV3Y!sL&dO2S9e!s|1f!$nE'!sJ%g!$r+/Y!$r+2!sq%O2Q9d!%AU,9h!$nA'!sl%i!$r$5Z!sB&jO2S9kQ2:Q9j!st&!sm'l!$nJ'!sQ%m!$r15[!sB&!$Km%9!&9l0S9o!$nP'!sN%p!$r72\!#XD%!%AI+9q!$nV'!sZ%r!$r=2]!s?$p!$nY-S9s!%EY+!sF%S9teS9uQ9t!$zM+Z!xl+v!$~n2[O!%M_6!&8U&O2Q6s!w&/w!$zD+!&8y'9xQ4sQ8U!sJ'y!$yx+!%@o'9z!%MG8]!sG+!'E&%9!'E&0S9|!$y~+!sS,}!%#&5^O!%#&3S9~!$z++!sF'S:0!%#05_O!%#0/_!%E>,:1!%E>/!sP'S:2eS:3Q:2!z|&!$u$$S:4!$vF/g!$vF2!&Ht&!xD&!s5%S:5!w,-:!%MT&!sC'7!$vO5!%Q^$S:!'\B%:8!}g0S:9!{-&!sN':!$vU5i!sB&!%mp%:;!wC1:<!{-&!sN'=!$v[2j!w94:>!{-&!sA%S:?!$va2!%OZ$!s0$!s\,@!{-,!sF%S:AeS:BQ:A!{-,e!#6L&:C!%&X2fO!%&X6!'Ze&O!%&X,!s:'S:D!w9/E!{@,!sH,F!%&a8g!sG+G!wC&G!#3K0:H!{j,!sS,I!%&g8!'[z&S:J!wM&J!wM2K!{j,!sS,L!%&m5iO!%&m3S:M!{j,!sF'S:N!%&s5jO!%&s/j!{j/O!{j0!sP'S:PeS:QQ:P!%N&a42!sx+!%MT%:!%%H$O2S:S!%N&44:!y;&!%MO%:!%MO':U!%N&74!'Vn':!#XR%:V!sY+W!%N&44:!t]&!${s$Q:X!t]+Y!$S:~!$S:2!$ReKu!$%1,r!&5r/!#w;GS:!xz%8Q8}!%B5$9V!#Pk5LS:[f0p+04E!#ko$4?!#Gg$OO!%M\~1`!t<&0O!,pV%4!#tm$S:\!%B'~!%B'~!%B'l!#pA%FO1Q9YO2e!#F$N9]Q9^Q9_Q9`Q9aQ!#Cg19cQ9fQ9gQ9hQ9iQ9lQ9mQ9oQ9pQ9qQ9rQ9sQ!#?R$9vQ9wQ9xQ9yQ9zQ9|Q9}Q9~Q:0Q:1Q!#;m$:4Q:6Q:7Q:9Q::Q:<Q:=Q:>Q:?Q:@Q!#8:$:CQ:EQ:FQ:HQ:IQ:KQ:LQ:MQ:NQ:OQ!#3qU!#3D$!~t%!~G%!}w`!%X~:8Xf!$QV&3!&Bb$!$^J]!#i^$!~',:O3S:]!$'>O!sc%9H!&M$&FO2S:^O3S:_Q5sQ!st+!$'9NS:`!u}-`Q9TQ1af1f!$#'$1!#}V&1!}P&a!tD&bQ1af2!v5$!#3W5!s+$MS:cf0!#xS$4?O1!#3b/4Ep!#W<%B!#wX~1aQ:\!u%&dQ!+1k&!#3x$v!s0&O!%Ny~!%Ny~!%NymQ1aQ9Yg02h?g02h_Q9\!&Rb$S:e!vU+!%Cz$v!s0&!vU$!#4D~!#4D~!#4D~!#4Dg!#hjS!#ug,9S!$\jC:fQ18!#s]%0!~F&yQ:a!~'1S:g!#>V%p+0!'}9$!}c~!tP$!#>8~!#>8~!#>8oy!#>1~!#>1~!#>1~!#>1h!$&'^!$#|,!#==?!#<|$!#~k+!#~gW9UQ1`Q:b!+<m,!#}b?4EO!$8E+4!+zG$!}n%g!#<S~!ts$d!ts$!}n~!}n~!}nn:e!u~%O@!'?$%FQ9YQ9\O4g02imp+03Wp+03V!&:n%T!#M|$WfIQ1UfHO!#r8?Sp!&$5$!#ic$Q!'1f@S!#jE%!-r623U!se%R!#jU+Q!#p}'!-qm$fWfGp!#q`$!&+`&2O2S:hQ2FfJf6faf1f!'0tXN!#Ue'i!#TD&!s>'!#h%-6o!#ho1:j!#hc%!#U3$S:k!{O+3VO2S:l!#jY2X!#^u/!sm'm!tY,Q!#V7'n!tY0Q!#jY9S!#jY8:o!#jY5!#ig%:p!tt,X!uV%9k!sd1q!#bC%!#iS%:r!#jA/Z!#jA2!#i3$O2Q9!&0d-:s!#b6%!#iR%:t!#]v/9!+;k%9!&+h1:u!#b%%!#iE%:v!#j15!#i,%:!-eQ$Q:w!#]Z1x!#b%%!sN'y!#j12!#i5$!#]P/z!#b%%!#iP%:{!#j12^!s?&|!s3$!s_,}!#b++!sI'~eS;0Q:~!#b++!#i7';1!#j42\O!#j46\!#j4+8T!vu-;2!#ar+!#ih';3!#f2/9{!vz&{!y30S;4!#a`+!#iV';5!#jL8!#i9';6!w+%;6!w+1;7!#a`+!sS,8!#jL5_!#jL5;9!#a`+!#i\';:!#jL5`!sD+;!s8,!sn,<!#ac/!sS,=eS;>Q;=!{2&!#iT%;?!#jO/h!#jO2!&<?&Q:!$RV,S;@!{2&!#iV%;A!w60:;!#`F%;!w62B!{2&!#iI%;C!#j55!#i1%;D!w+&D!w+2E!{2&!sN'F!#j52k!vz5G!{2&!#iT%;H!#j52l!s?&I!s3$!s_,J!{2,!sI'KeS;LQ;K!{2,!#i%';M!#j82gO!#j86!#hd&O2Q:G!vu/N!{2,!#i0';O!#3-/:!+'R%:J!#3-0;P!{2,!#hv';Q!#il8!#hY';R!w+&R!w+2S!{2,!sS,T!#il5!#i-+!w6-U!{2,!#h|';V!#il5k!sD+W!s8,!sn,X!{20!sS,YeS;ZQ;Y!#iob3!sx+[!vt%;!#6d$O2S;\!#io5!{6%S;!%zZ%;!%zZ&S;^!#io8!+@d';_!sY&_!sY+`!#io5;!t]&a!sT&a!t]+b!#QXV:ZQ!#gY&F!#YI%@!#@[$P!#gY~!#gY+1O!#gY&7!#@-$;c!&6I~!&6I~!&6I~!&6I9:iQ:jQ:kQ:mQ:nQ!#@T1:pQ:qQ:rQ:sQ:tQ:uQ:vQ:xQ:yQ:zQ:{Q:}Q!#<d$;1Q;2Q;3Q;4Q;5Q;7Q;8Q;9Q;:Q;<Q!#8d$;?Q;@Q;AQ;BQ;CQ;EQ;FQ;GQ;HQ;JQ!#5H$;MQ;NQ;OQ;PQ;QQ;SQ;TQ;UQ;VQ;XQ!}HV!|s%!|K%!{v%!{NZ`Q!#cJ,@O1!{S04Fp+03O!#cJ~!#cJ%;cQ2FO2!#cG+!{f$v!s0&O2!{b~!{b~!{b~!{b~!{b~!{b~!{bVfQ!#a5&!{N$0!#a5~!#a5%!#7l~!#7l~!#7ll!+iCC!$]+A4>Q:^!%%N'!+hJ:!+Y}$F!+h:+fLOH!'nX%GQ:h!/Jc%2kP!$Jc0XfJQ1UfIO!#WQ?T!#V|%K!#V|2V!#Vq$S!#V|+RO3fHf7O8g02m4g02nLp!'L;&!/>IL!s/-2C!'6+B!s$$2g02ogp+03Y!uN%KQ1Uf!-X/$3U!u6&L!u63W!u'%T!'pl$Sf!v2$!s'$Jp+03Qp+03Of9f0f8p!+xe&Vp!&l+/Up!&tj&gOFQ1SfK!s`,!#Ee%JO1O4Q3qQ1OfL!$KjBI!$Kj2X!$Kj+M!u63X!/NT'Kp+02j!$Kg8R!$v8&+03GQ2^fIfHfG!$J|/!-SL$S;dO2!s>3bO2S;e!/Q\$fDfC!$Kl&!sN3!$Kd4;d!$Kd0;e!$Kd&6p!$q^&!wF$!uB$!$Kx$!$Lj&!$Kd$l!&r;%kQ2jfJ!'qh-31LfLp!&o`&k!u]$p!w?'P!w?&KO!,#H+fM!w@CJ!w@3Y!w@,N!w@3Y!w@+!tT$k!'w3+fJ!$J}+O!u6%!w<-!vd3!v+Ip+02if0f7f3f2Q4IQ4Jp!,Y6$FQ6GQ1]fM!u_,N!u_CK!u_3Z!u_,O!u_3Z!u_+M!w5$!'yl4!/UB/3S!z'-HQ2^fJfIfH!yC0Q!z'&f!z'2Q!z'&gO!&w1,PO!'yU/3L!yj%df0!vc'!sj3!zG6f!zG2g!zG'7p!wF;!$T5&!zG%m!'y1%lQ2jfK!zG,p+02OfMfLf[fKfZ!uc%!ti,!$Tz'YfXfTf;!$T&&f6f3OKO5i3M3a3!'op$MO]O7i3N3FP'pB213Ni3O4SCF!s4%Oi3P4SZ!sB&Pi3Q3ZS!s3%Qi3R3IZ!s3%Rg032jQ6HO1g0345!%]OQ!#e#'!&iG';!&ui%!wF04^Q8E!#T'$!#T1&i!#d\%!$=:$S;jQ!#d\'T!$R&4V!#[7/!sj'k!tN,!,Pk&S;l!tN0O!#fO9Q!#fO8;m!#fO5!&e$$S;nQ:l!$Qx2!#fk%;!#i&2;p!#^N%!$Rg$!#fW/X!#fW2!$?,&Q;oO!&A22!sB%!#ZI%9eQ2:Q9!&DY7!#gk$!#Z6/9j!#Y|$9jQ!&@h5!#gV$!#f02!#WO$Q!&@h3[!sT2:!#gG$!sL,!#]f&!#g2%;qeQ;q!#]c+Y!#bz&!#el1ZO!#el6Z!#el+!wy+!s:,!vA-!sB2Q4sQ6t!v6+!sD&!#g;&!#aL/8!-b-$Q8TQ!&Kh8!#ft&!#e?5]!#e?4!#]0+]!s^4;6!sA&^O!'g28!#fU+reQ;r!yQ&e!vO1p+03f!#dv2f!vE,!s5/!y[2f!v;+!#`~+5!#`~%5!{n0!yc&g!vN5:8!#ls%8!yc7h!vI4p!#ef'!yc5i!v?3Dp+03j!yc5!#ec&seQ;s!yc,d!#aS&!#dE1eO!#dE6!$P0&!yc/!s:,!yc5!sB'!#dN0D!vN&D!}33!s\&!,+L'!}8/:!/+_%:G!y{:!#ee&!#d05!#eD&!y{8h!s^4;!,f:%3i!y{:!#eF+teQ;t!#cjb1!su+!'lV%;!'lV&!#cg59!x6&v!sQ&v!zu'!#cd7!+~n&S;w!sV&w!sV+!#ca39!tT&x!sQ&x!tT&!#RRV95Q!%j&+2>!#RP~Q!%io~!%io~!%ioi!#?LN;hQ;iQ;jQ;kQ;lQ!#=;1;nQ;!'v=H!#6U$]!#3A0p!#yF$!#=$0^!{1':|!#6K3^!~{5!#6{$_!zH&y!zH&y!#302!sK,!#3'/6u!#3'$6u!#6X6`!~~4p!&~4'!#6X4a!sT2!th%!&`[$!s0$!#6b4!sC%S;zeQ;z!#6b+_!#=G9`!#=G7`!#=G+;;!#6S6`!#=8,!~P43a!~P+!#|A%;{!#:52!sP2!#|;8b!sn+!'6&%;|!#6w9b!#=t<c!#=t>c!s^4!tK+d!s^+!s5'!#7-7!sM'S;}eQ;}!zT&k!w31p!%FD$!#>'0l!w%+I!zT4l!v|57!-Cs%7\!vj3p!'N2+!ve/9N!#D^%N!zG7n!vN4p+03o!vI6!s>-!#{V04!&]U$!s0$!zG4!sC&S;~eQ;!$'Y,j!#>'9k!#>'7k!#>'+;W!zG7k!#=t6!x2+l!#:t&<!&_W$Q<0!}|3!sP2!#{P8m!sn+!%0g%<1!zG:m!#>@<n!#>@>n!s^4!tK+o!s^+!s5'!zG8!sM'S<2eQ<2f4!&ai0!#<~+0!sO+3!v3&!,@i$O2f;!&a=0!xU&!'|\%<4!sU&4!zw'!#>X0!t,&3!{w'<!#Ej%<!#Ej&fI!ta4!t,%!t\%6!sU&6!t\'P!&an$56!%7<]!$Zk:!%or&!s63!%q908Xf2!%qV/!%pe,O!+%0Y!%DyF!+t<'!%`g_!sr%4B!sr38rO8!%odD8v!tKD!%:_862Q9Q!t=/v!%a/Q!x'-97Q3wQ8w!{V%!{\&!|-$f!}8$!+Ol'ef3O2f4O!&L[&!,7>-!s+2!$]-0!%;R'Q3^fgp!,uN&>O!+_R$!%;\y_!#D\~!#D\~!#D\gO3O6i3S2KPpB013Si3T3ST'!s3$Ti3U3MI!s3%Ui3V3SOE!s3$Vi3W3HA!s@%Wi3X2L!s?%X!yL$!,Tu$!+rV$!+TN$!+rF$!+sV$!+sN$!#cC$!+s>$8i3Y3a2!su%Yi3Z3a1!s3%Zi3[3a0!s3%[!sS$9!s+$:!s+$;!s+$=!s+$?!s+$@Oni3\3HA!&LI$\O5i3]4SZS!%=p$]i3^4SZP!s4%^i3_3CW!s3%_i3`3C!sN&`i3a3!s['ai3b3FR!s3%bi3c3ST!s3%ci3d3R!s3&di3e3MI!s3%ei3f3WM!s3%fi3g3MU!s3%g!tv$<!s+$>OlO7i3h3BZT!sC$hi3i2_H!s2$i!+Sq$n200100001012!s/$0!'q]$1i3j3BZ!s3%j!sS?2!sS$k4INZ!s4%k!t/%i3l4BM1!%KX$l!t=Em4BTO!y?%m!sT+1!sT;n2BN!s2$n!sREo2BK!s2$o!sR?212Bi3p3INB!u=$pi3q3INL!s3$qi3r3_H!w'%ri3s3_H!t-%s!uPC!w5Kt3RW!%o%$t!uIEu3RW!%oe$u!sSEv3R!zE&v!uwA31i3w3AHI!s3$wi3x3ALO!s3$xi3y3LO!sM%yi3z2LI!sy$zi3{2P!s2%{!u\E|2S!sR%|!u-E}2PS!s2$}!sRE~2S!+[d$~!sRD402SMpB0140!sRE12S8!sR$1!sRE22S!s2$42!sRE33PV!u#$43!sSE43PV!u$%4!sSE53PV!u%%5!sSE63PV!u&%6!sSE73SPL!sS$7!sSE83SPH!sS$8!sSE94SP!#30$49!sTE:2G!{5$4:!{5D4;1!~Y$4;i4<2MR!s2$<i4=3SZ!yr$4=i4>3SZP!s3$>i4?2CW!s2$?i4@3C!x@&@i4A3OPQ!s3$Ai4B2!se&Bi4C3SSZ!s3$Ci4D3IK!s@%Di4E2Z!wP%Ei4F2Z!}g$4Fi4G2Z!u7%Gi4H3IN!sd%Hi4I2U!sK%Ii4J4FST!u3%Ji4K3PV!wB%Ki4L4S!#6%%4Li4M3LO!tA%Mi4N3LO!yn%Ni4O2RT!s2$Oi4P2S!s2%Pi4Q2M!};$4Qi4R2B!yq%Ri4S2L!v@%Si4T2H!sn%Ti4U2F!t<%Ui4V3GEO!s3$Vi4W1!v0%Wi4X2fc!s2$Xi4Y2F!sn%Yi4Z3x!#5Z$4Zi4[3x3!vo%[i4\3x!#<^$4\i4]3x2!vJ%]i4^3x!#=S$4^i4_3x!#=f$4_i4`3x!#=y$4`i4a3x!#>4$4ai4b3x!#>G$4bi4c3x!#>Z$4ci4d3x!#>m$4di4e3x!#?$$4ei4f3x1!tP%fi4g3x1!tP%gi4h3x1!tP%hi4i3x!z[&ii4j3x1!tP%ji4k3x1!tP%ki4l3!&#j%4li4m3!&$-%4mi4n3!+-m%4ni4o2!+/?$4oi4p2!,4=$4pi4q2!,4W$4qi4r2!,4q$4ri4s2!,53$4si4t2!,5[$4ti4u2!,6'$4ui4v4rest!s4$vi4w3bzb!s3$wi4x2k!y3%xi4y3blk!s3$ypB012Ai4z4mode!s:$zi4{3opq!s3${i4|2pv!s2$|i4}2lo!s2$}i4~2sp!s2$~i501mpB0150i512F!zl$51i523LB!zl$52i532L!yG$53i542!tu%54i551d!s1$5i563RNG!s3$6i573La!tn$57o").
Qed.

                                                                                                                   
                                                                                                                      
  Definition iend_walkZ : Prop :=
    forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS) (st : PStateA)
           (LO LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (sp lo : Z) (ist : inflate_state) (z : zstrm) (pv opq mode W : Z)
           (bzb : ablock) (kS : ablk3),
      AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
      List.NoDup (map fst (d_blocks d)) ->
      mem_inv psegs m -> stk psegs m lo sp -> rt_cellsA m ->
      ATOP + 4096 <= lo -> lo + 64 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
      rng RNG lo (al_top Lay - lo) ->
      In [AFREE_PC; A_IE_RA_W] (al_U Lay) -> In [AFREE_PC; A_IE_RA_S] (al_U Lay) ->
                                                                                          
      In bzb (map to_ablock LO ++ FK) -> ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb -> pv mod 8 = 0 ->
      0 <= opq < 2 ^ 64 ->
                                                           
      aieA_geo sp lo pv (ab3_addr kS) -> aieA_fp RNG sp pv (ab3_addr kS) ->
      shz0 psegs m (pv + 56) 32 -> shz0 psegs m (ab3_addr kS) 96 -> pv + 112 <= lo ->
                                                                       
      bmapA (d_blocks d) LBL (is_self_blk ist) = Some kS ->
      ab3_addr kS + 96 <= ab3_addr kS + ab3_size kS ->                                                           
      match is_window_blk ist with
      | Some iW => exists kW, bmapA (d_blocks d) LBL iW = Some kW /\ W = ab3_addr kW /\ iW <> is_self_blk ist
      | None => W = 0
      end ->
                                      
      rw_cells psegs m (pv + 56) (aie_strm (ab3_addr kS) AddrAU.f_zcalloc AddrAU.f_zcfree opq) ->
      rw_cells psegs m (ab3_addr kS) [C8 (wz pv); C4 (wz mode)] ->
      rw_cells psegs m (ab3_addr kS + 88) [C8 (wz W)] ->
      IE_HEAD <= mode <= IE_SYNC -> Inflate.inflateStateCheck ist = false ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => Inflate.inflateEnd_m hk ist (mkZCall [] 0 z)) d) st
        (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' /\                     
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
             ms' = MS (mkR ra (wz sp) gp (wz RATP_A) t0' t1' t2' s0 s1 (wz Z_OK)
                           a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc None m' (seg_rom psegs)
             /\ fst r = zret0 z Z_OK
             /\ snd r = sd_blocks d (bremsA (ie_freesA ist) (d_blocks d))
             /\ AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) m'
             /\ psa_so st' = psa_so st
             /\ mem_inv psegs m' /\ stk psegs m' lo sp /\ rt_cellsA m'
             /\ rw_cells psegs m' (pv + 56) [C8 (wz 0)]
             /\ (forall a, 0 <= a < 2 ^ 64 ->
                   aclient (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) sp a ->
                   ~ (pv + 56 <= a < pv + 64) ->
                   m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)))
        (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_IE) fc None m (seg_rom psegs)).

  Theorem iend_walkZ_ok : iend_walkZ.
  Proof.
    unfold iend_walkZ.
    intros Lay RNG d st LO LBL FK m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc sp lo ist z pv opq mode W bzb kS
      HA LR NDB MI ST RT LOA LOS SP16 STOP FSTK TW TS INZ Z1 Z2 Z8 OPQ GEO FP SZP0 SZS0 PVL BS SSZ WIN ZS CS0 CW MR CHK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (proj1 ST) as LO0.
    pose proof GEO as (_ & _ & SPH & _ & PV0 & _).
    pose proof (In_LOFK LO LBL FK bzb INZ) as INZ0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INZ0) as (BZ0 & _ & BZT).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BZ0.
                                                                         
    assert (ZPRES : forall (LB' : list ablock) SP (m0 m' : mem) A cs, apres LB' SP m0 m' -> rw_cells psegs m0 A cs ->
              In bzb LB' -> pv + 56 <= A -> A + Z.of_nat (cells_size cs) <= pv + 88 -> rw_cells psegs m' A cs).
    { intros LB' SP m0 m' A cs KP RC IN B1 B2.
      eapply (rw_cells_pres_blkA AI); [exact KP| exact RC| exact IN| ..]; lia. }
                                                                  
    unfold zliftD. apply A_zallocA.implMDA_getD. cbv beta.
    rewrite (inflateEnd_runA _ _ _ _ _ CHK). cbn [zg_log zg_tick zg_sched32 zg_cfg zc_strm].
    rewrite app_nil_r, rev_iend_freesA.
    eapply (A_hookF.implMDA_bindD RNG (replay (map ZF (ie_freesA ist))) _ d st
      (fun (pr : unit * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
         snd pr = sd_blocks d (bremsA (ie_freesA ist) (d_blocks d))
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' /\                     
         exists (m1 m' : mem) (jk : list byte) (u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 : word),
           ms' = MS (mkR (wz A_IE_RA_S) (wz (sp - 64)) gp (wz RATP_A) u5 u6 u7 (wz (pv + 56)) (wz (pv + 72))
                         u10 u11 u12 u13 u14 u15 u16 u17
                         (wz (pv + 80)) (wz SHB) (wz (shadow_of (pv + 56))) (wz (shadow_of (pv + 72))) s6
                         s7 s8 s9 s10 s11 u28 u29 u30 u31)
                    FR (wz A_IE_RA_S) fc None m' (seg_rom psegs)
           /\ munch [(sp - 64, sp)] m m1 /\ wmono psegs m m1 /\ aieA_frame sp m1 jk ra s0 s1 s2 s3 s4 s5
           /\ AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) m'
           /\ psa_so st' = psa_so st /\ mem_inv psegs m' /\ stk psegs m' lo (sp - 64) /\ rt_cellsA m'
           /\ apres (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) (sp - 64) m1 m'
           /\ rw_cells psegs m' (pv + 56) [C8 (wz (ab3_addr kS))] /\ shz0 psegs m' (pv + 56) 32)).
    -                             
      unfold ie_freesA. destruct (is_window_blk ist) as [iW|] eqn:EW; cbn [oblkA app map].
      +                                                   
        destruct WIN as (kW & BW & EWa & DWS). subst W.
        assert (BS1 : bmapA (blk_remove iW (d_blocks d)) (lremA iW (d_blocks d) LBL) (is_self_blk ist) = Some kS)
          by (rewrite LibRepAP.bmapA_rem; [exact BS| exact NDB| intros E; apply DWS; symmetry; exact E| exact LR]).
        eapply (aie_winZ Lay RNG d st LO LBL FK m sp lo pv opq mode iW kW kS bzb [ZF (is_self_blk ist)]);
          [exact GEO| exact FP| exact HA| exact LR| exact BW| exact MI| exact ST| exact RT| exact LOA| exact LOS
          | exact STOP| exact PVL| exact FSTK| exact TW| exact INZ| exact Z1| exact Z2| exact Z8
          | exact (LibRepAP.bmapA_In _ _ _ _ BS1)| exact SSZ| exact ZS| exact OPQ
          | exact CS0| exact CW| exact SZP0| exact SZS0| exact MR| ].
        intros RNG1 st1 m1 m2 jk u5 u6 u7 u13 u14 u15 u16 u17 u28 u29 u30 u31 MU1 WM1 FR1 LE1 HA2 SO2 MI2 ST2 KP2 SZP2.
        assert (LR1 : lbl_relA (blk_remove iW (d_blocks d)) (lremA iW (d_blocks d) LBL)) by (apply lbl_relA_remove; exact LR).
        eapply (aie_stZ Lay RNG1 (sd_blocks d (blk_remove iW (d_blocks d))) st1 LO (lremA iW (d_blocks d) LBL) FK
                  m2 sp lo pv opq (is_self_blk ist) kS);
          [exact HA2| rewrite d_blocks_sdA; exact LR1| rewrite d_blocks_sdA; exact BS1| exact MI2| exact ST2| exact LOA
          | exact LOS| exact SP16| exact STOP| exact PV0| exact PVL
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE1| exact FSTK|];
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_atop; lia
          | exact TS| ].
        intros RNG2 st2 m3 v5 v6 v7 b0 b1 b2 b3 b4 b5 b6 b7 v28 v29 v30 v31 LE2 HA3 SO3 MI3 ST3 KP3.
        rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
        cbn [ZHooksD.replayD]. apply A_zallocA.implMDA_retD. apply evtF_done.
        assert (ZS1 : rw_cells psegs m1 (pv + 56) (aie_strm (ab3_addr kS) AddrAU.f_zcalloc AddrAU.f_zcfree opq)).
        { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1|]. cbn [disjoint_from fst snd cells_size csize aie_strm].
          repeat split; try exact I; lia. }
        pose proof (apres_stepA AI LO (is_self_blk ist) (blk_remove iW (d_blocks d)) (lremA iW (d_blocks d) LBL) FK (sp - 64)
                      m1 m2 m3 KP2 KP3) as KPF.
        pose proof (In_LOFK LO (lremA iW (d_blocks d) LBL) FK bzb INZ) as IZ2.
        pose proof (In_LOFK LO (lremA (is_self_blk ist) (blk_remove iW (d_blocks d)) (lremA iW (d_blocks d) LBL)) FK bzb INZ)
          as IZ3.
        cbn [snd]. rewrite bremsA_two, lremsA_two.
        split; [reflexivity|].
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ LE1 LE2)|].
        exists m1, m3, jk, v5, v6, v7, b0, b1, b2, b3, b4, b5, b6, b7, v28, v29, v30, v31.
        split; [reflexivity|].
        split; [exact MU1|]. split; [exact WM1|]. split; [exact FR1|].
        split; [exact HA3|].
        split; [rewrite SO3, SO2; reflexivity|].
        split; [exact MI3|]. split; [exact ST3|].
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA3 RT)|].
        split; [exact KPF|].
        split.
        { apply (rw_cells_hdA _ _ _ _ [C8 (wz AddrAU.f_zcalloc); C8 (wz AddrAU.f_zcfree); C8 (wz opq)]).
          eapply ZPRES; [exact KPF| exact ZS1| exact IZ3| lia| cbn; lia]. }
        eapply (zshz_keepA _ _ _ _ _ _ _ _ _ m2 m3 bzb); [exact HA2| exact HA3| exact IZ2| exact IZ3| exact KP3| lia| lia
                                                       | lia| lia| exact SZP2].
      +                                                 
        subst W.
        apply A_zallocA.implMDA_prefix.
        eapply A_iendF.aieA_enter0_ok; [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZS| exact CS0| exact CW
                                       | exact SZP0| exact SZS0| lia| lia| reflexivity| exact OPQ| exact MR| ].
        intros m1 jk a3n MU1 WM1 MI1 RT1 ST1 FR1 ZS1 CS1 CW1 SZP1 SZS1.
        apply evtF_done.
        assert (HA1 : AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m1).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HA| exact MU1| exact WM1|].
          constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
        eapply (aie_stZ Lay RNG d st LO LBL FK m1 sp lo pv opq (is_self_blk ist) kS);
          [exact HA1| exact LR| exact BS| exact MI1| exact ST1| exact LOA| exact LOS| exact SP16| exact STOP| exact PV0
          | exact PVL| exact FSTK| exact TS| ].
        intros RNG2 st2 m3 v5 v6 v7 b0 b1 b2 b3 b4 b5 b6 b7 v28 v29 v30 v31 LE2 HA3 SO3 MI3 ST3 KP3.
        cbn [ZHooksD.replayD]. apply A_zallocA.implMDA_retD. apply evtF_done.
        pose proof (In_LOFK LO (lremA (is_self_blk ist) (d_blocks d) LBL) FK bzb INZ) as IZ3.
        cbn [snd]. rewrite bremsA_one, lremsA_one.
        split; [reflexivity|].
        split; [exact LE2|].
        exists m1, m3, jk, v5, v6, v7, b0, b1, b2, b3, b4, b5, b6, b7, v28, v29, v30, v31.
        split; [reflexivity|].
        split; [exact MU1|]. split; [exact WM1|]. split; [exact FR1|].
        split; [exact HA3|].
        split; [exact SO3|].
        split; [exact MI3|]. split; [exact ST3|].
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA3 RT)|].
        split; [exact KP3|].
        split.
        { apply (rw_cells_hdA _ _ _ _ [C8 (wz AddrAU.f_zcalloc); C8 (wz AddrAU.f_zcfree); C8 (wz opq)]).
          eapply ZPRES; [exact KP3| exact ZS1| exact IZ3| lia| cbn; lia]. }
        eapply (zshz_keepA _ _ _ _ _ _ _ _ _ m1 m3 bzb); [exact HA1| exact HA3| exact INZ0| exact IZ3| exact KP3| lia| lia
                                                       | lia| lia| exact SZP1].
    -                                                       
      intros [] d5 st5 RNG5 ms5 (ED5 & LE5 & m1 & m5 & jk & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17
                                  & u28 & u29 & u30 & u31 & EMS & MU1 & WM1 & FR1 & HA5 & SO5 & MI5 & ST5 & RT5 & KP5
                                  & ZC5 & SZ5).
      cbn [snd] in ED5. subst d5 ms5.
      apply A_zallocA.implMDA_modify_ret.
      assert (FR5 : aieA_frame sp m5 jk ra s0 s1 s2 s3 s4 s5).
      { unfold aieA_frame in *. eapply (rw_cells_pres_stkA AI); [exact KP5| exact FR1| lia| lia| cbn; lia]. }
      pose proof (In_LOFK LO (lremsA (ie_freesA ist) (d_blocks d) LBL) FK bzb INZ) as IZ5.
      pose proof GEO as (_ & _ & _ & SPL & _).
                                                                                        
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_fakez AI _ _ _ _ _ HA5) as SCF5.
      eapply A_iendF.aieA_zfs_ok; [exact GEO| exact (aieA_fpz_fpkZ Lay RNG RNG5 _ _ m5 bzb sp pv _ LE5 SCF5 HA5 IZ5 Z1 Z2 SPL FP)
                                  | exact ST5| exact MI5| exact FR5| exact ZC5| exact SZ5| ].
      intros m6 b1 MU6 WM6 MI6 ST6 ZS6 SZ6.
      split; [exact LE5|].
      exists u5, u6, u7, b1, u12, u13, u14, u15, u16, u17, u28, u29, u30, u31, m6.
      split; [reflexivity|].
      split; [reflexivity|].
      split; [cbn [snd]; apply A_hookF.sd_alloc_n_selfA|].
      assert (HA6 : AHEAPa Lay RNG5 (psa_m st5) (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) m6).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HA5| exact MU6| exact WM6|].
        constructor; [| constructor]. right; left. exists bzb. split; [exact IZ5|]. cbn [fst snd]. lia. }
      split; [exact HA6|].
      split; [exact SO5|]. split; [exact MI6|]. split; [exact ST6|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA5 HA6 RT5)|].
      split; [exact ZS6|].
      intros a Ha HC NX.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres_weaken CI _ _ (sp - 64) sp m1 m5 KP5
                    ltac:(lia) (fun b Hb => Hb)) as KP5'.
      destruct (KP5' a Ha HC) as [E5 W5].
      pose proof (ZdEndA7.aclient_lt_atopA AI _ _ _ _ _ _ _ HA5 HC) as AL.
      assert (E1 : m1 (wa a) = m (wa a)).
      { apply MU1. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
      assert (E6 : m6 (wa a) = m5 (wa a)).
      { apply MU6. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
      split; [rewrite E6, E5, E1; reflexivity|].
      intros W0. apply WM6. apply W5. apply WM1. exact W0.
  Qed.
End Walk.
