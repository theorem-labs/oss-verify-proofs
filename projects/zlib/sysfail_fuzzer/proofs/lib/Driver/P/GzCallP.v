(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.      
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzCall.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
   
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.                   
  Variable rauxv_okS : mem -> Z -> Prop.
   
  Variable str_out : Z -> Z -> Prop.
   
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  

  Variable rclientS : list block -> Z -> Z -> Prop.
  

  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.

   
  Definition cstr_at (m : mem) (a : Z) (s : list Z) : Prop :=
    bytes_at psegsS m a (zbytes (s ++ [0])) /\ Forall (fun c => 0 < c < 256) s
    /\ str_out a (Z.of_nat (length s) + 1).

  

  Definition gz_dpre (D : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (sp tp : word) (lo B : Z) : Prop :=
    RHEAP st (LB ++ LBL) m /\ lbl_relS (DState.d_blocks d) LBL /\ List.NoDup (map fst (DState.d_blocks d))
    /\ rauxv_okS m B /\ bv_unsigned sp <= B
    /\ sys_pre psegsS SYS_B D m (DslZlibS.zt_sys (DState.d_t d)) sp tp lo
    /\ errno_pre psegsS SYS_B D m sp tp (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))
    /\ sched_rep m d
    /\ ATOP <= lo
    

    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
       <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried.

  

  Definition gz_xsys (tp : word) (a : Z) : Prop :=
    (PLAN_TAB SYS_B <= a < SYS_END SYS_B) \/ (errno_addr tp <= a < errno_addr tp + 4) \/ sched_fp a.

  

  Definition gz_str_kept (LBs : list block) (sp tp : word) (a n : Z) : Prop :=
    forall x, a <= x < a + n -> rclientS LBs (bv_unsigned sp) x /\ ~ gz_xsys tp x.

  

  Definition gz_dpost (sp tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m : mem) (st' : PState) (d' : DS)
      (m' : mem) (LBL' : list block) (B : Z) : Prop :=
    mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rauxv_okS m' B
    /\ RHEAP st' (LB ++ LBL') m' /\ lbl_relS (DState.d_blocks d') LBL'
    /\ rpresS (LB ++ LBL) (bv_unsigned sp) (fun a => X a \/ gz_xsys tp a) m m'
    /\ sys_cells psegsS SYS_B m' (DslZlibS.zt_sys (DState.d_t d'))
    /\ rw_cells psegsS m' (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d')))]
    /\ sched_rep m' d'
     
    /\ (forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)).

  

  Definition gz_ids_ok (bl : list (N * (bptr * Z))) (n : Z) : Prop :=
    Forall (fun x => Z.of_N (fst x) < n) bl /\ List.NoDup (map fst bl).

  

  Definition gz_locale_ok (m : mem) (tp : word) : Prop :=
    48 <= bv_unsigned tp
    /\ exists L c : word, ro_cells psegsS m (bv_unsigned tp - 48) [C8 L] /\ ro_cells psegsS m (bv_unsigned L + 40) [C8 c]
        
       /\ (forall i, 0 <= i < 8 -> seg_rom psegsS (Mem.wa (bv_unsigned L + 40 + i)) <> None).

   
  Definition gz_xpre (TICKS : Z) (d : DS) (ra sp tp : word) (fc : bv 32) (m : mem) (B : Z) : Prop :=
    tp = Z_to_bv 64 RATPS /\ bv_unsigned sp mod 16 = 0 /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc
    /\ B <= 2^47 /\ prelro0S m /\ gz_locale_ok m tp
    /\ 0 <= DState.d_sched32 d < 2^32 /\ 0 <= DState.d_alloc_n d /\ DState.d_alloc_n d + TICKS < 2^31
    /\ Forall (fun b => 0 <= b < 256) (DState.d_cfg d)
    /\ gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d).

   
  Definition gz_xpost (fc' : bv 32) (st' : PState) : Prop :=
    frm0 fc'
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st'))
       <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried.

   
  Definition gz_call_pre (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) : Prop :=
    gz_dpre D m st d LB LBL sp tp lo B /\ gz_xpre TICKS d ra sp tp fc m B.
  Definition gz_call_post (sp tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z) : Prop :=
    gz_dpost sp tp LB LBL X lo m st' d' m' LBL' B /\ gz_xpost fc' st'
     
    /\ List.NoDup (map fst (DState.d_blocks d')) /\ gz_ids_ok (DState.d_blocks d') (DState.d_alloc_n d').

  

  Definition gz_whinv (m : mem) (L : N -> option block) (p : Z) (g : gzst) : Prop :=
    GzWriteRun.gz_wokw g
    /\ (gz_size g <> 0 -> exists b s k, gz_in g = Some (b, s) /\ L b = Some k
          /\ rw_cells psegsS m (p + 136) [c8 (gz_ptr_val (blk_addr k) (gz_next_in g))]).

  

  Definition GZ_RHEAP_FRAME : Prop :=
    forall (st : PState) (LB : list block) (m m' : mem),
      RHEAP st LB m -> Frame.wmono psegsS m m' -> (forall x : word, bv_unsigned x < ATOP -> m' x = m x) ->
      RHEAP st LB m'.
  Definition GZ_RHEAP_BELOW : Prop :=
    forall (st : PState) (LB : list block) (m : mem) (k : block),
      RHEAP st LB m -> In k LB -> 0 <= blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP.
  Definition GZ_RPRES_STK : Prop :=
    forall (LB : list block) (lo sp : Z) (X : Z -> Prop) (m m' : mem),
      ATOP <= lo -> (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) -> Frame.wmono psegsS m m' ->
      (forall x : word, ~ (lo <= bv_unsigned x < sp) -> m' x = m x) ->
      rpresS LB sp X m m'.
  

  Definition GZ_RAUXV_FRAME : Prop :=
    forall (m m' : mem) (B : Z),
      rauxv_okS m B -> Frame.wmono psegsS m m' ->
      (forall x : word, bv_unsigned x < ATOP \/ B <= bv_unsigned x -> m' x = m x) ->
      rauxv_okS m' B.
  Definition GZ_SCHED_FRAME : Prop :=
    forall (m m' : mem) (d : DS),
      sched_rep m d -> Frame.wmono psegsS m m' -> (forall x : word, sched_fp (bv_unsigned x) -> m' x = m x) ->
      sched_rep m' d.
  Definition GZ_SCHED_BELOW : Prop :=
    forall a : Z, sched_fp a -> 0 <= a < ATOP.
  Definition GZ_PRELRO_FRAME : Prop :=
    forall (m m' : mem),
      prelro0S m -> Frame.wmono psegsS m m' -> (forall x : word, bv_unsigned x < ATOP -> m' x = m x) ->
      prelro0S m'.

   
   
  Definition gz_in_blks (LB : list block) (a : Z) : Prop :=
    exists k, In k LB /\ blk_addr k <= a < blk_addr k + blk_size k.
   
  Definition GZ_RHEAP_HSTORE : Prop :=
    forall (st : PState) (LB : list block) (m m' : mem),
      RHEAP st LB m -> Frame.wmono psegsS m m' ->
      (forall x : word, bv_unsigned x < ATOP -> ~ gz_in_blks LB (bv_unsigned x) -> m' x = m x) ->
      RHEAP st LB m'.
   
  Definition GZ_RAUXV_HSTORE : Prop :=
    forall (st : PState) (LB : list block) (m m' : mem) (B : Z),
      rauxv_okS m B -> RHEAP st LB m -> Frame.wmono psegsS m m' ->
      (forall x : word, (bv_unsigned x < ATOP /\ ~ gz_in_blks LB (bv_unsigned x)) \/ B <= bv_unsigned x -> m' x = m x) ->
      rauxv_okS m' B.
   
  Definition GZ_PRELRO_HSTORE : Prop :=
    forall (st : PState) (LB : list block) (m m' : mem),
      prelro0S m -> RHEAP st LB m -> Frame.wmono psegsS m m' ->
      (forall x : word, bv_unsigned x < ATOP -> ~ gz_in_blks LB (bv_unsigned x) -> m' x = m x) ->
      prelro0S m'.
  

  Definition GZ_RPRES_X : Prop :=
    forall (LB : list block) (lo sp : Z) (X : Z -> Prop) (m m' : mem),
      ATOP <= lo -> (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) -> Frame.wmono psegsS m m' ->
      (forall x : word, ~ (lo <= bv_unsigned x < sp) -> ~ X (bv_unsigned x) -> m' x = m x) ->
      rpresS LB sp X m m'.
   
  Definition GZ_HEAP_APART_XSYS : Prop :=
    forall (st : PState) (LB : list block) (m : mem) (a : Z),
      RHEAP st LB m -> gz_in_blks LB a -> ~ gz_xsys (Z_to_bv 64 RATPS) a.

   
   
  Definition gz_tsys (tp : word) (a : Z) : Prop :=
    (PLAN_TAB SYS_B <= a < SYS_END SYS_B) \/ (errno_addr tp <= a < errno_addr tp + 4).
  Definition GZ_RHEAP_TSYS : Prop :=
    forall (st : PState) (LB : list block) (m m' : mem),
      RHEAP st LB m -> Frame.wmono psegsS m m' ->
      (forall x : word, bv_unsigned x < ATOP -> ~ gz_in_blks LB (bv_unsigned x) ->
         ~ gz_tsys (Z_to_bv 64 RATPS) (bv_unsigned x) -> m' x = m x) ->
      RHEAP st LB m'.
  Definition GZ_RAUXV_TSYS : Prop :=
    forall (st : PState) (LB : list block) (m m' : mem) (B : Z),
      rauxv_okS m B -> RHEAP st LB m -> Frame.wmono psegsS m m' ->
      (forall x : word, (bv_unsigned x < ATOP /\ ~ gz_in_blks LB (bv_unsigned x)
                         /\ ~ gz_tsys (Z_to_bv 64 RATPS) (bv_unsigned x)) \/ B <= bv_unsigned x -> m' x = m x) ->
      rauxv_okS m' B.
  Definition GZ_PRELRO_TSYS : Prop :=
    forall (st : PState) (LB : list block) (m m' : mem),
      prelro0S m -> RHEAP st LB m -> Frame.wmono psegsS m m' ->
      (forall x : word, bv_unsigned x < ATOP -> ~ gz_in_blks LB (bv_unsigned x) ->
         ~ gz_tsys (Z_to_bv 64 RATPS) (bv_unsigned x) -> m' x = m x) ->
      prelro0S m'.
  Definition GZ_SCHED_APART_TSYS : Prop :=
    forall a : Z, sched_fp a -> ~ gz_tsys (Z_to_bv 64 RATPS) a.
   
  Definition GZ_RPRES_BLK : Prop :=
    forall (LB : list block) (sp : Z) (X : Z -> Prop) (m m' : mem) (a : Z),
      rpresS LB sp X m m' -> 0 <= a < 2^64 -> gz_in_blks LB a -> ~ X a ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsS m (Mem.wa a) <> None -> wview psegsS m' (Mem.wa a) <> None).

   
  Definition GZ_PRELRO_RPRES : Prop :=
    forall (st : PState) (LB : list block) (sp : Z) (X : Z -> Prop) (m m' : mem),
      prelro0S m -> RHEAP st LB m -> (forall a, X a -> gz_in_blks LB a) ->
      rpresS LB sp (fun a => X a \/ gz_xsys (Z_to_bv 64 RATPS) a) m m' ->
      prelro0S m'.
  

   
  Definition GZ_SCHED_DSTATE : Prop :=
    forall (m : mem) (d d' : DS), sched_rep m d ->
      DState.d_sched32 d' = DState.d_sched32 d -> DState.d_alloc_n d' = DState.d_alloc_n d ->
      DState.d_cfg d' = DState.d_cfg d -> sched_rep m d'.

  

  Definition GZ_RPRES_CLIENT : Prop :=
    forall (LB : list block) (sp : Z) (X : Z -> Prop) (m m' : mem) (a : Z),
      rpresS LB sp X m m' -> 0 <= a < 2^64 -> rclientS LB sp a -> ~ X a ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsS m (Mem.wa a) <> None -> wview psegsS m' (Mem.wa a) <> None).
   
  Definition GZ_RCLIENT_ABOVE : Prop :=
    forall (LB : list block) (sp a : Z), sp <= a -> rclientS LB sp a.
  Definition GZ_RCLIENT_MONO : Prop :=
    forall (LB LB' : list block) (sp sp' a : Z),
      rclientS LB sp a -> sp' <= sp -> (gz_in_blks LB a -> gz_in_blks LB' a) -> rclientS LB' sp' a.
   
  Definition GZ_TSYS_BELOW : Prop :=
    forall a : Z, gz_tsys (Z_to_bv 64 RATPS) a -> a < ATOP.
   
  Definition GZ_RHEAP_POS : Prop :=
    forall (st : PState) (LB : list block) (m : mem) (k : block),
      RHEAP st LB m -> In k LB -> 0 < blk_addr k.
  

  Definition GZ_TLS_CLIENT : Prop :=
    forall (LB : list block) (sp i : Z), 0 <= i < 8 ->
      rclientS LB sp (bv_unsigned (Z_to_bv 64 RATPS) - 48 + i)
      /\ ~ gz_xsys (Z_to_bv 64 RATPS) (bv_unsigned (Z_to_bv 64 RATPS) - 48 + i).

  

  Definition GZ_RHEAP_DISJ : Prop :=
    forall (st : PState) (LB : list block) (m : mem) (k1 k2 : block),
      RHEAP st LB m -> In k1 LB -> In k2 LB -> blk_id k1 <> blk_id k2 ->
      blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1.
  

  Definition gz_bkeep (d d' : DS) (LBL : list block) (X : Z -> Prop) : Prop :=
    forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
      ZHooksD.blk_lookup x (DState.d_blocks d') = Some e
      \/ (forall k, In k LBL -> blk_id k = fst e -> forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a).
  

  Definition GZ_BMAP_KEEP : Prop :=
    forall (bl : list (N * (bptr * Z))) (LBL : list block) (bl' : list (N * (bptr * Z))) (LBL' : list block)
           (x : N) (k : block),
      lbl_relS bl LBL -> lbl_relS bl' LBL' -> List.NoDup (map blk_id LBL') -> bmapS bl LBL x = Some k ->
      ZHooksD.blk_lookup x bl' = ZHooksD.blk_lookup x bl -> In k LBL' -> bmapS bl' LBL' x = Some k.

  

   
  Definition GZ_RPRES_SHIFT : Prop :=
    forall (LB : list block) (lo spk sp : Z) (X X' : Z -> Prop) (m m' : mem), ATOP <= lo -> lo <= spk <= sp ->
      (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) -> rpresS LB spk X m m' ->
      (forall a, X a -> X' a \/ (spk <= a < sp)) -> rpresS LB sp X' m m'.
   
  Definition GZ_RHEAP_TLS : Prop :=
    forall st LB m a, RHEAP st LB m -> gz_in_blks LB a ->
      ~ (bv_unsigned (Z_to_bv 64 RATPS) - 48 <= a < bv_unsigned (Z_to_bv 64 RATPS) - 40).
   
  Definition GZ_TLS_BELOW : Prop := bv_unsigned (Z_to_bv 64 RATPS) - 40 <= ATOP.
   
  Definition BMAP_IN : Prop :=
    forall (bl : list (N * (bptr * Z))) (LBL : list block) (b : N) (k : block), bmapS bl LBL b = Some k -> In k LBL.
  

  Definition GZ_RCLIENT_SPLIT : Prop :=
    forall (LB : list block) (sp a : Z), rclientS LB sp a -> sp <= a \/ a < ATOP \/ gz_in_blks LB a.
  

  Definition gz_skeep (sp : word) (m m' : mem) : Prop :=
    forall a, bv_unsigned sp <= a < 2^64 -> wview psegsS m (Mem.wa a) <> None -> wview psegsS m' (Mem.wa a) <> None.
  

  Definition GZ_RPRES_DROP_STK : Prop :=
    forall (LB : list block) (lo sp : Z) (X X' : Z -> Prop) (m m' : mem), rpresS LB sp X m m' -> ATOP <= lo ->
      (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) -> (forall a, X a -> X' a \/ lo <= a < sp) ->
      rpresS LB sp X' m m'.
  

  Definition gz_lkeep (d d' : DS) (LBL LBL' : list block) : Prop :=
    forall (x : N) (e : bptr * Z) (k : block), ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
      ZHooksD.blk_lookup x (DState.d_blocks d') = Some e -> bmapS (DState.d_blocks d) LBL x = Some k -> In k LBL'.
End GzCall.
