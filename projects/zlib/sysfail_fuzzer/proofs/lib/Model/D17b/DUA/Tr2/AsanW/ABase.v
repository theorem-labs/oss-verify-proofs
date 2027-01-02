(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ABase to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/ABase.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation amem := (word -> option byte).

 
 

Definition AMALLOC_SYM : Z := AddrA.f___interceptor_trampoline_malloc.     
Definition AFREE_SYM : Z := AddrA.f___interceptor_trampoline_free.       
Definition AMALLOC_PC : Z := (AddrA.f____interceptor_malloc + 0xc8).      
Definition AFREE_PC : Z := (AddrA.f____interceptor_free + 0x138).        
Definition AMALLOC_STACK : Z := 4096.      
Definition AFREE_STACK : Z := 8192.


Definition ATP : Z := addr! (AddrA.d_builtin_tls + 0xc8).            
        
Definition AREQMAX : Z := 2^29 - 2^16.     
Definition UDEPTH : nat := 28%nat.         

 
Definition AIMG_LO : Z := AddrA.img_lo.
Definition AIMG_HI : Z := AddrA.img_hi.


 
Definition ARELRO_LO : Z := AddrA.seg2_lo.
Definition ARELRO_HI : Z := AddrA.seg2_hi.
 

 


Definition KLS : Z := addr! (KLOW - 4096).
Definition sclr (a n : Z) : Prop := a + n <= KLS \/ (addr! KHIGH) <= a.
Definition iclr (a n : Z) : Prop := 4096 <= a /\ (a + n <= AIMG_LO \/ AIMG_HI <= a).
Section ABLK. Context {rc : runConstT}.
Definition ablk (lo hi : Z) : Prop := (AIMG_HI <= lo /\ hi <= KLS) \/ ((addr! KHIGH) <= lo /\ hi <= ATOP).

Lemma ablk_sub : forall lo hi lo' hi', ablk lo hi -> lo <= lo' -> hi' <= hi -> ablk lo' hi'.
Proof. intros lo hi lo' hi' H A B. unfold ablk, AIMG_HI, KLS in *. lia. Qed.
 
Lemma ablk_lin : forall lo hi, ablk lo hi -> AIMG_HI <= lo /\ 0 <= lo /\ hi <= ATOP /\ hi + 8 <= 2^47.
Proof. intros lo hi H. atop_facts. unfold ablk, AIMG_HI, KLS in *. lia. Qed.
 
 
 
 
 
 
Lemma ablk_app_blk : forall lo hi, ablk lo hi -> lo <= hi -> app_blk lo hi.
Proof. intros lo hi H LE. atop_facts. unfold ablk, app_blk, AIMG_HI, KLS, KLOW, KHIGH, KEND in *. lia. Qed.
 
Lemma ablk_clear_band : forall lo hi a, ablk lo hi -> KLS <= a < (addr! KHIGH) -> ~ (lo <= a < hi).
Proof. intros lo hi a H B. unfold ablk, AIMG_HI, KLS in *. lia. Qed.
Lemma ablk_disj_band : forall lo hi, ablk lo hi -> hi <= KLS \/ (addr! KHIGH) <= lo.
Proof. intros lo hi H. unfold ablk in H. lia. Qed.
 
 
 
 
 
 
Definition wclr (iv : Z * Z) : Prop := AIMG_HI <= fst iv /\ sclr (fst iv) (snd iv - fst iv).
Lemma wclr_high : forall lo hi, (addr! KHIGH) <= lo -> wclr (lo, hi).
Proof. intros lo hi H. unfold wclr, sclr, AIMG_HI. cbn [fst snd]. lia. Qed.
Lemma wclr_ablk : forall lo hi a b, ablk lo hi -> lo <= a -> b <= hi -> wclr (a, b).
Proof. intros lo hi a b H A B. unfold wclr, sclr, ablk, AIMG_HI, KLS in *. cbn [fst snd]. lia. Qed.
 
 
Lemma wclr_disjoint_band : forall W a n, Forall wclr W -> KLS <= a -> a + n <= (addr! KHIGH) -> disjoint_from W a n.
Proof.
  intros W a n FW H1 H2. induction W as [|[lo hi] W IH]; [exact I|]. inversion FW as [|y l F1 F2]; subst.
  unfold wclr, sclr in F1. cbn [fst snd] in F1. cbn. split; [lia| apply IH; exact F2].
Qed.
 
 
Lemma shad_in_band : forall a, 0 <= a < 2^47 -> KLS + 4096 <= shad a < (addr! KHIGH).
Proof. intros a H. rewrite shad_div. unfold KLS, ASHOFF. Z.div_mod_to_equations. lia. Qed.
End ABLK.



Definition ARELRO_SH_BYTES : list byte :=
  map (Z_to_bv 8)
    (repeat 0 92                        
     ++ repeat 0 20 ++ repeat 0xf9 4    
     ++ repeat 0 4 ++ repeat 0xf9 4     
     ++ repeat 0 4 ++ repeat 0xf9 4     
     ++ repeat 0 4 ++ repeat 0xf9 4     
     ++ repeat 0 10 ++ repeat 0xf9 6    
     ++ repeat 0 868).                  

 


Definition artcells (m : amem) : Prop :=
     rw_cells asegs m (addr! (AddrA.sec_got_lo + 0x40)) [C8 (Z_to_bv 64 AddrA.d__ZN11__sanitizer14PageSizeCachedE)]                                    
  /\ rw_cells asegs m (addr! (AddrA.sec_got_lo + 0x50)) [C8 (Z_to_bv 64 AddrA.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrA.d___asan_shadow_memory_dynamic_address);
                                C8 (Z_to_bv 64 AddrA.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrA.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrA.d__ZN6__asan11kHighMemEndE)]    
  /\ rw_cells asegs m (addr! (AddrA.sec_got_lo + 0xbc8)) [C8 (Z_to_bv 64 AddrA.d__ZN6__asan21replace_intrin_cachedE)]                                    
  /\ rw_cells asegs m AddrA.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrA.f_memcpy); C8 (Z_to_bv 64 AddrA.f_memset)]          
  /\ rw_cells asegs m AddrA.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 (addr! KLOW))]                                 
  /\ rw_cells asegs m AddrA.d___asan_option_detect_stack_use_after_return [C4 (Z_to_bv 64 1)]                                           
  /\ rw_cells asegs m AddrA.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]                          
  /\ rw_cells asegs m AddrA.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 (addr! (2^47 - 1))); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]    
  /\ rw_cells asegs m AddrA.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)]                                            
  /\ rw_cells asegs m AddrA.d__ZN6__asanL19malloc_context_sizeE [C4 (Z_to_bv 64 30)]                                          
  /\ rw_cells asegs m AddrA.d__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)]                                        
  /\ rw_cells asegs m (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x20) [C8 (Z_to_bv 64 (addr! (30 * 2^32 + 2^16)))]                                
  /\ rw_cells asegs m (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 18446744073709551615)]                                     
   
  

  /\ rw_cells asegs m AddrA.d__ZN14__interception13real_vfprintfE [C8 (Z_to_bv 64 AddrA.f_vfprintf); C8 (Z_to_bv 64 AddrA.f_vsnprintf)]
  /\ rw_cells asegs m AddrA.d__ZN14__interception11real_memchrE [C8 (Z_to_bv 64 AddrA.f_memchr)]                                    
  /\ rw_cells asegs m AddrA.d__ZN14__interception9real_readE [C8 (Z_to_bv 64 AddrA.f_read)]                                    
  /\ rw_cells asegs m AddrA.d__ZN14__interception11real_fwriteE [C8 (Z_to_bv 64 AddrA.f_fwrite)]                                    
  /\ rw_cells asegs m AddrA.d__ZN14__interception12real_strnlenE [C8 (Z_to_bv 64 AddrA.f_strnlen)]                                    
  /\ rw_cells asegs m AddrA.d__ZN14__interception11real_memchrE [C8 (Z_to_bv 64 AddrA.f_memchr)]                                    
  /\ rw_cells asegs m (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x50) [C8 (Z_to_bv 64 4294967296)]                                  
  /\ rw_cells asegs m (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8) [C8 (Z_to_bv 64 (addr! (Z.ones 64 / 255)))]                           
   
  /\ rw_cells asegs m (AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x60) [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m AddrA.d__ZN11__sanitizer17current_verbosityE [C4 (Z_to_bv 64 0)]
  

  /\ rw_cells asegs m AddrA.d__ZN14__interception11real_strlenE [C8 (Z_to_bv 64 AddrA.f_strlen)]
  

  

  /\ rw_cells asegs m (addr! (shad (AddrA.d_configuration_table - 92 * 8))) [CB 1024 ARELRO_SH_BYTES].

 
Definition in_ranges (l : list (Z * Z)) (a : Z) : Prop := exists iv, In iv l /\ fst iv <= a < snd iv.

 
 
 
Definition AINSTANCE : Z := AddrA.d__ZN6__asanL8instanceE.      
Definition AFLAGS : Z := AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE.         
Definition ACFLAGS : Z := AddrA.d__ZN11__sanitizer21common_flags_dont_useE.        
Definition AINITED : Z := AddrA.d__ZN6__asanL11asan_initedE.        
Definition ACANPOISON : Z := AddrA.d__ZN6__asanL17can_poison_memoryE.     
        
        
        
        
       
    
 Definition APGSZ : Z := AddrA.d__ZN11__sanitizer14PageSizeCachedE.          
Definition ATSDI : Z := AddrA.d__ZN6__asanL14tsd_key_initedE.          
Definition ATSDK : Z := AddrA.d__ZN6__asanL7tsd_keyE.          
Definition ATP88 : Z := addr! (ATP - 88).        
Definition ATSD : Z := AddrA.d___pthread_tsd_main.           
 
 
Definition GOT_PGSZ : Z := addr! (AddrA.sec_got_lo + 0x40).       
Definition GOT_CFLAGS : Z := addr! (AddrA.sec_got_lo + 0x50).     
      
     
     
     
    
  

 
 

Record alayout := mkALayout {
  al_V : nat -> Z;             
  al_w : bool;                 
  al_U : list (list Z)         
}.
 
Definition al_sp0 (L : alayout) : Z := 32768 * al_V L 0%nat + 16 * al_V L 6%nat.        
Definition al_top (L : alayout) : Z := page_round_up_Z (al_sp0 L - 0xa0).               
Definition al_bot (L : alayout) : Z := al_top L - 8388608.                             
Definition al_t (L : alayout) : Z := 4096 * al_V L 240%nat.                              
Definition al_ctx (L : alayout) : Z := 4096 * al_V L 241%nat.                            
Definition al_space_beg (L : alayout) : Z := 4096 * (al_V L 221%nat - al_V L 222%nat) + 65536.
Definition al_ptr_array (L : alayout) : Z := 4096 * al_V L 239%nat.
Definition al_nodes (L : alayout) : Z := 4096 * al_V L 485%nat.                          
Definition al_store (L : alayout) : Z := 4096 * al_V L 486%nat.                          
Definition al_fake (L : alayout) : Z := 4096 * al_V L 406%nat.                           
Definition AUMAX : Z := 4096.                                                            

Inductive abkind := ABHeap (p : aptr) | ABFake (cls : Z).
Record ablock := mkABlock { ab_kind : abkind; ab_addr : Z; ab_size : Z }.
Notation HB p A n := (mkABlock (ABHeap p) A n).

Definition in_block (LB : list ablock) (a : Z) : Prop :=
  exists b, In b LB /\ ab_addr b <= a < ab_addr b + ab_size b.
Definition in_fake (LB : list ablock) (a : Z) : Prop :=
  exists cls A n, In (mkABlock (ABFake cls) A n) LB /\ A <= a < A + n.

Definition abkind_eqb (k k' : abkind) : bool :=
  match k, k' with
  | ABHeap p, ABHeap p' => (p =? p')%N
  | ABFake c, ABFake c' => c =? c'
  | _, _ => false
  end.
Definition lb_remove (p : aptr) (LB : list ablock) : list ablock :=
  filter (fun b => negb (abkind_eqb (ab_kind b) (ABHeap p))) LB.
 
Definition hb_ids (LB : list ablock) : list aptr :=
  flat_map (fun b => match ab_kind b with ABHeap p => [p] | ABFake _ => [] end) LB.

 
Definition ablock_range {rc : runConstT} (A n : Z) : Prop :=
  ablk A (A + n) /\ 0 <= n /\ A + n <= ATOP /\ A mod 16 = 0.      

 
Definition ablock_shadow (m : amem) (A n : Z) : Prop :=
  forall g, 0 <= g -> 8 * g < n ->
    m (wa (shad A + g)) = Some (Z_to_bv 8 (if 8 * g + 8 <=? n then 0 else n - 8 * g)).

 
 

 
Inductive uchain (m : amem) (top pc : Z) : Z -> Z -> nat -> list Z -> Prop :=
| uc_stop : forall prev frame k,
    ~ (prev < frame /\ frame < top - 16 /\ frame mod 8 = 0 /\ (0 < k)%nat) ->
    uchain m top pc prev frame k []
| uc_lowpc : forall prev frame k fp ra,
    prev < frame -> frame < top - 16 -> frame mod 8 = 0 -> (0 < k)%nat ->
    bytes_at asegs m (frame - 16) (le8 (Z_to_bv 64 fp)) ->
    bytes_at asegs m (frame - 8) (le8 (Z_to_bv 64 ra)) ->
    0 <= ra < 4096 ->
    uchain m top pc prev frame k []
| uc_step : forall prev frame k fp ra tr,
    prev < frame -> frame < top - 16 -> frame mod 8 = 0 -> (0 < k)%nat ->
    bytes_at asegs m (frame - 16) (le8 (Z_to_bv 64 fp)) ->
    bytes_at asegs m (frame - 8) (le8 (Z_to_bv 64 ra)) ->
    4096 <= ra < 2^64 -> 0 <= fp < 2^64 ->
    uchain m top pc frame fp (if ra =? pc then k else Nat.pred k) tr ->
    uchain m top pc prev frame k ((if ra =? pc then [] else [ra]) ++ tr).

 
Lemma uchain_frame : forall m m' top pc prev frame k tr,
  uchain m top pc prev frame k tr ->
  (forall a, frame - 16 <= a < top -> m' (wa a) = m (wa a)) ->
  uchain m' top pc prev frame k tr.
Proof.
  intros m m' top pc prev frame k tr H. induction H as [prev frame k Hn | prev frame k fp ra H1 H2 H3 H4 B1 B2 Hra | prev frame k fp ra tr H1 H2 H3 H4 B1 B2 Hra Hfp HC IH]; intros HM.
  - apply uc_stop. exact Hn.
  - eapply uc_lowpc; eauto.
    + destruct B1 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd. rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
    + destruct B2 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd. rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
  - eapply uc_step; eauto.
    + destruct B1 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd. rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
    + destruct B2 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd. rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
    + destruct (Z_lt_le_dec frame fp) as [LT|GE].
      * apply IH. intros a Ha. apply HM. lia.
      *  
        inversion HC; subst; [apply uc_stop; assumption | exfalso; lia | exfalso; lia].
Qed.
