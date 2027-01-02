                                                                                                                   
                                                                                                                     
                                                                                                                
                                                                                                                        
                                                                                                             
                                                    
                                
                                                                                                                  
                                                      
                                                                                                                 
                                                                                                          
                                                       
                                                                                                                 
                   
                                                                                                                   
                                                                                                                    
                                                                                                       
                                                                                      
                                                                                                                 
                                                                                                                        
                                                                           
                                                                                                                        
                                                                                                                         
                                                                                                                   
                                                                                                              
                                                                                                            
                                                                                                     
                                                                                                                 
                                              
                                                                                                                
                                                    
                                                                                                               
                                                                                                  
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanQTot AsanQTotM AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Gap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require BackingAlgebra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlanSound.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HwFaA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require AsanPlan.
Import ListNotations.
Open Scope Z_scope.

Definition in_rng (a lo n : Z) : Prop := lo <= a < lo + n.

                                                                            
Definition carved (st : astate) (a : Z) : Prop :=
  (exists c, 1 <= c <= 31 /\
     (in_rng a (region_beg st c) (c_mapped_user (get_cls st c)) \/
      in_rng a (region_beg st c + K_FREEARR_OFF) (c_mapped_free_array (get_cls st c))))
  \/ in_rng a (a_space_beg st + K_SPACE_SIZE) 0x1000.

                                                                                                         
Definition ptr_committed (st : astate) (a : Z) : Prop := in_rng a (a_ptr_array st) (8 * a_nres st).

                                      
Definition carved_total (st : astate) : Z :=
  fold_right Z.add 0
    (map (fun c => c_mapped_user (get_cls st c) + c_mapped_free_array (get_cls st c)) (map Z.of_nat (seq 1 31)))
  + 0x1000.
                                                                                                                        
                                                                                                                    
                                                                                                               
Definition secs (st : astate) (xs : list (Z * Z)) : list (Z * Z) := asec_ranges st ++ xs.
Definition sec_totalx (st : astate) (xs : list (Z * Z)) : Z :=
  fold_right Z.add 0 (map (fun iv => snd iv - fst iv) (secs st xs)).
Definition sec_total (st : astate) : Z := sec_totalx st [].

                      
Record mok_kinvx (B6 L6 B8 NL0 : Z) (st : astate) (xs : list (Z * Z)) (mo : Model) : Prop := MKINV {
  mk_space_map : In (Z_to_bv 64 B6, Z_to_bv 64 L6) (vm_maps (m_vmmaps mo));
  mk_space_in : B6 <= a_space_beg st /\ a_space_beg st + K_SPACE_SIZE + 0x1000 <= B6 + L6;
  mk_ptr_map : In (Z_to_bv 64 B8, Z_to_bv 64 K_PTRARR_RESERVE) (vm_maps (m_vmmaps mo)) /\ a_ptr_array st = B8;
  mk_carved : forall a, B6 <= a < B6 + L6 ->
      (carved st a <-> ~ MainExport.in_ivs a (vm_noaccess (m_vmmaps mo)));
  mk_ptr : forall a, B8 <= a < B8 + K_PTRARR_RESERVE ->
      (ptr_committed st a <-> ~ MainExport.in_ivs a (vm_noaccess (m_vmmaps mo)));
  mk_nolazy : forall a, (carved st a \/ ptr_committed st a) ->
      page_in_ranges (page_base (Z_to_bv 64 a)) (m_vm_lazy mo) = false;
  mk_sec : forall mb e, In (mb, e) (secs st xs) ->
      In (Z_to_bv 64 mb, Z_to_bv 64 (e - mb)) (vm_maps (m_vmmaps mo))
      /\ (forall a, mb <= a < e -> ~ MainExport.in_ivs a (vm_noaccess (m_vmmaps mo))
                               /\ page_in_ranges (page_base (Z_to_bv 64 a)) (m_vm_lazy mo) = false);
  mk_nonlazy : nonlazy_bytes mo <= NL0 + carved_total st + 8 * a_nres st + sec_totalx st xs
}.
Definition mok_kinv (B6 L6 B8 NL0 : Z) (st : astate) (mo : Model) : Prop := mok_kinvx B6 L6 B8 NL0 st [] mo.

                                                                                                         
Definition shadow_pages_boundx (st : astate) (xs : list (Z * Z)) : Z :=
  (carved_total st + 8 * a_nres st + sec_totalx st xs) / 8 / page_size
  + 2 * (31 + 1 + Z.of_nat (length (secs st xs))).
Definition shadow_pages_bound (st : astate) : Z := shadow_pages_boundx st [].

Record mok_finvx (NA0 : Z) (k : Z) (st : astate) (xs : list (Z * Z)) (mo : Model) (RNG : footprint) (A : alw)
    : Prop := MFINV {
  mf_fp : footprint_ok (m_vm_lazy mo) A RNG;
  mf_fin : exists L, List.NoDup L /\ (forall p, A p -> In p L) /\
             Z.of_nat (length L) <= NA0 + shadow_pages_boundx st xs + 2 * k
}.
Definition mok_finv (NA0 k : Z) (st : astate) (mo : Model) (RNG : footprint) (A : alw) : Prop :=
  mok_finvx NA0 k st [] mo RNG A.

                                                                                                             
                                                                                                                   
                                                                                                                  
                                                                                                                  
                                                                                                                    
                                                                                                                     
                                                                             
Record mok_kext (B6 L6 B8 N0 Y0 : Z) (st : astate) (xs : list (Z * Z)) (mo : Model) : Prop := MKEXT {
  mx_align : a_space_beg st mod K_ALIGN = 0;
  mx_seps : AsanPlanSound.APS.seps (vm_maps (m_vmmaps mo));
  mx_resv : 0 <= B6 /\ 0 <= B8
            /\ region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 B6) (Z_to_bv 64 L6) = true
            /\ region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 B8) (Z_to_bv 64 K_PTRARR_RESERVE) = true
            /\ B6 + L6 <= alloc_top (m_vmmaps mo) /\ B8 + K_PTRARR_RESERVE <= alloc_top (m_vmmaps mo)
            /\ AsanPlan.AP.MBASE_MIN <= bv_unsigned (vm_mmap_base (m_vmmaps mo))                                                                                          
            /\ Gap.CEIL <= alloc_top (m_vmmaps mo) <= 2 ^ 47;                                                  
  mx_shadow : (forall ib, In ib [(LOW_SHADOW_ADDR, LOW_SHADOW_LEN); (HIGH_SHADOW_ADDR, HIGH_SHADOW_LEN)] ->
                In (Z_to_bv 64 (fst ib), Z_to_bv 64 (snd ib)) (vm_maps (m_vmmaps mo))
                /\ region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 (fst ib)) (Z_to_bv 64 (snd ib)) = true
                /\ region_free (vm_noaccess (m_vmmaps mo)) (Z_to_bv 64 (fst ib)) (Z_to_bv 64 (snd ib)) = true)
              /\ In (Z_to_bv 64 GAP_ADDR, Z_to_bv 64 GAP_LEN) (vm_maps (m_vmmaps mo));                                 
                                                                                                                 
                                                                                              
  mx_place : forall mb e, In (mb, e) (secs st xs) ->
               0 < mb < e /\ mb mod 4096 = 0 /\ e mod 4096 = 0 /\ e <= alloc_top (m_vmmaps mo)
               /\ (e <= LOW_SHADOW_ADDR \/ HIGH_SHADOW_ADDR + HIGH_SHADOW_LEN <= mb)
               /\ mb + 8192 <= e;                                                                                  
                                                                                                    
  mx_count : Z.of_nat (length (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo))) <= N0 + Z.of_nat (length (secs st xs))
             /\ live_bytes (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) <= Y0 + sec_totalx st xs;
  mx_wf : BackingAlgebra.model_ivs_wf mo /\ m_vm_materialized mo = [];
  mx_nres : a_nres st mod K_CHUNKS_BLOCK = 0;
                                                                                                                       
                                                                                                       
  mx_owned : noaccess_pages_owned (m_vmmaps mo);
                                                                                                                       
                 
  mx_lazy_owned : forall p, page_in_ranges p (m_vm_lazy mo) = true ->
                    exists b s, In (b, s) (vm_maps (m_vmmaps mo))
                      /\ bv_unsigned b < bv_unsigned p + page_size /\ bv_unsigned p < bv_unsigned b + bv_unsigned s;
                                                                                                                   
                                                                                         
  mx_secs_sep : List.NoDup (map fst (secs st xs))
                /\ forall mb e, In (mb, e) (secs st xs) ->
                     (e <= B6 \/ B6 + L6 <= mb) /\ (e <= B8 \/ B8 + K_PTRARR_RESERVE <= mb);
                                                                                                                     
                                 
  mx_lazy_al : forall q, In q (m_vm_lazy mo) -> bv_unsigned (fst q) mod 4096 = 0 /\ bv_unsigned (snd q) mod 4096 = 0
}.

Definition shadow_pages_boundy (st : astate) (xs : list (Z * Z)) : Z :=
  shadow_pages_boundx st xs + a_nres st / K_CHUNKS_BLOCK.

                                                         
Definition sec_page (st : astate) (xs : list (Z * Z)) (p : word) : Prop :=
  exists mb e y, In (mb, e) (secs st xs) /\ shad mb <= y < shad e /\ p = page_base_of y.

                                                                                                                     
                                                                                                                    
                                                                                                      
Record mok_finvy (NA0 k : Z) (st : astate) (xs : list (Z * Z)) (mo : Model) (RNG : footprint) (A : alw) : Prop := MFINVY {
  my_fp : footprint_ok (m_vm_lazy mo) A RNG;
  my_fin : exists L, List.NoDup L /\ (forall p, A p -> In p L \/ sec_page st xs p) /\
             Z.of_nat (length L) + 2 * Z.of_nat (length (secs st xs))
               <= NA0 + (carved_total st + 8 * a_nres st) / 8 / page_size + 2 * (31 + 1)
                  + a_nres st / K_CHUNKS_BLOCK + 2 * k;
                                                                                                                  
                                                  
  my_nw : forall b j, RNG b j -> 0 <= b /\ b + Z.of_nat j <= 2 ^ 64
}.

                                                                                                    
Definition kinc (n : Z) : Z := if AsanCtrl.is_primary n then 0 else 1.

                                                                                                                    
Section Calls.
  Variables (NMAX : nat) (ATOP : Z) (RESV : list (Z * Z)) (B6 L6 B8 NL0 NA0 N0 Y0 : Z) (H : Z -> Z).
                                                                                                                     
  Variables (CARVE_MAX PTR_MAX SEC_MAX K_SEC : Z).
                                                                                                                
  Variable RMAP_MAX : Z.
                                                                                                                       
                                              
  Local Notation TSQ := (tsafeQ node nstepA (D17b.ASU.MokA.MokA.PhiA NMAX) D17b.ASU.MokA.MokA.fstepS2 D17b.ASU.MokA.MokA.alw_stepA (acct_ok NMAX)).

                                                                                                                     
                                                                                                         
                                                                                                                  
                                        
  Definition ROOM_MAX (lim : Z) : Prop :=
    NL0 + CARVE_MAX + PTR_MAX + SEC_MAX + Z.of_nat NMAX * page_size <= lim
    /\ NA0 + (CARVE_MAX + PTR_MAX + SEC_MAX) / 8 / page_size + 2 * (32 + SEC_MAX / (2 * page_size))
         + PTR_MAX / (8 * K_CHUNKS_BLOCK) + 2 * K_SEC <= Z.of_nat NMAX
                                                                                                               
                                                                                                                 
                                                 
    /\ (N0 + SEC_MAX / (2 * page_size) + 2) * (RMAP_MAX + 4095) + Y0 + SEC_MAX + RMAP_MAX <= Gap.CEIL - Gap.FLOOR.

                                  
  Definition within (st : astate) : Prop :=
    carved_total st <= CARVE_MAX /\ 8 * a_nres st <= PTR_MAX /\ sec_total st <= SEC_MAX.

                                                                                      
  Definition kall (st : astate) (mo : Model) : Prop :=
    mok_kinv B6 L6 B8 NL0 st mo /\ mok_kext B6 L6 B8 N0 Y0 st [] mo.

                                                                                                                    
                                                                                                                      
                                                                                                            
                                                                                                             
                                                                                                                    
                                                                                                                      
                                                                                             
  Definition CAPH : Prop := forall st, akeep st -> HighWaterA.ahw st -> HighWaterA.hw_ok H st ->
    HwFaA.fa_ok st -> carved_total st <= CARVE_MAX.

                                                     
  Definition AMALLOC_SAFE : Prop :=
    CAPH ->
    forall lim st mo RNG A k n,
      ROOM_MAX lim -> lim <= vm_limit (m_vmmaps mo) -> 0 <= k -> k + kinc n <= K_SEC ->
      akeep st -> HighWaterA.ahw st -> HighWaterA.hw_ok H st -> HwFaA.fa_ok st -> 0 <= n ->
      minvA mo -> m_halted mo = None ->                                                                         
      (is_primary n = true -> cls_room (get_cls st (class_id (needed_size n)))
                              /\ held st [] 0 (class_id (needed_size n)) <= H (class_id (needed_size n))) ->
      (is_primary n = false -> sec_room st) ->
      (is_primary n = false -> sec_map_size n <= RMAP_MAX) ->                                             
                                                                                                                    
      8 * (a_nres st + K_CHUNKS_BLOCK) <= PTR_MAX ->
      sec_total st + (if is_primary n then 0 else sec_map_size n) <= SEC_MAX ->
      kall st mo -> mok_finvy NA0 k st [] mo RNG A ->
      TSQ RNG A (aembed ATOP (amalloc ATOP RESV st n)) mo
        (eQ (fun '(st', _) RNG' A' mo' =>
               exists k', k <= k' <= k + kinc n /\ kall st' mo' /\ mok_finvy NA0 k' st' [] mo' RNG' A')).

                                                                                                              
                                                                                                            
  Definition AFREE_SAFE : Prop :=
    CAPH ->
    forall lim st mo RNG A k p ch,
      ROOM_MAX lim -> lim <= vm_limit (m_vmmaps mo) -> 0 <= k <= K_SEC ->
      akeep st -> HighWaterA.ahw st -> HighWaterA.hw_ok H st -> HwFaA.fa_ok st ->
      minvA mo -> m_halted mo = None ->                                                   
      (a_live st) !! p = Some ch -> 0 <= chunk_size ch <= Q_MAX ->
      cls_room (get_cls st K_BATCH_CLASS) -> held st [] 0 K_BATCH_CLASS <= H K_BATCH_CLASS ->
      8 * a_nres st <= PTR_MAX -> sec_total st <= SEC_MAX ->                                                    
      kall st mo -> mok_finvy NA0 k st [] mo RNG A ->
      TSQ RNG A (aembed ATOP (afree st (Some p))) mo
        (eQ (fun st' RNG' A' mo' => kall st' mo' /\ mok_finvy NA0 k st' [] mo' RNG' A')).
End Calls.
