(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateSync InflateHead GzHeader
  InflateCarDef InflateCarReq.
Import ListNotations.
Open Scope Z_scope.

 
Definition car4 (st : InflateState.inflate_state) : Prop :=
  InflateCarDef.CAR st /\ InflateCarReq.CARq st /\ InflateCarReq.CARw st /\ InflateState.is_head st = 0.

 
Definition gz_init2_car_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (z : ZIface.zstrm) (g : St) (st : InflateState.inflate_state)
         (zr : ZIface.ZRet) (g' : St),
    Inflate.inflateInit2_m InflateState.ivar_16 hooks (ZIface.mkZCall [] 0 z) 31 g = Prog.MRet ((Some st, zr), g') ->
    car4 st.

 
Definition gz_resetH_car_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (z : ZIface.zstrm) (g : St)
         (st' : InflateState.inflate_state) (z' : ZIface.zstrm) (rc : Z) (g' : St),
    car4 st -> InflateSync.inflateResetH_m hooks st z g = Prog.MRet ((st', z', rc), g') -> car4 st'.

 
Definition gz_inflate_hm_car_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (inp : list Z) (left : Z)
         (z : ZIface.zstrm) (g : St) (st' : InflateState.inflate_state) (zr : ZIface.ZRet) (hd' : GzHeader.gz_header)
         (g' : St),
    car4 st -> Z.of_nat (length inp) <= 65536 -> 0 <= left < 4294967296 ->
    InflateHead.inflate_hm InflateState.ivar_16 hooks st (ZIface.mkZCall inp left z) ZIface.Z_NO_FLUSH
      GzHeader.gz_header_zero g = Prog.MRet (((st', zr), hd'), g') ->
    car4 st'.



Definition wbytes (st : InflateState.inflate_state) : Prop :=
  forall i, 0 <= i < ZIface.arr_len (InflateState.is_window st) -> 0 <= ZIface.arr_get (InflateState.is_window st) i < 256.
Definition wb (st : InflateState.inflate_state) : Prop := car4 st /\ wbytes st.

 
Definition gz_init2_wb_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (z : ZIface.zstrm) (g : St) (st : InflateState.inflate_state)
         (zr : ZIface.ZRet) (g' : St),
    Inflate.inflateInit2_m InflateState.ivar_16 hooks (ZIface.mkZCall [] 0 z) 31 g = Prog.MRet ((Some st, zr), g') ->
    wb st.

 
Definition gz_resetH_wb_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (z : ZIface.zstrm) (g : St)
         (st' : InflateState.inflate_state) (z' : ZIface.zstrm) (rc : Z) (g' : St),
    wb st -> InflateSync.inflateResetH_m hooks st z g = Prog.MRet ((st', z', rc), g') -> wb st'.

 
Definition gz_inflate_hm_wb_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (inp : list Z) (left : Z)
         (z : ZIface.zstrm) (g : St) (st' : InflateState.inflate_state) (zr : ZIface.ZRet) (hd' : GzHeader.gz_header)
         (g' : St),
    wb st -> Forall (fun b => 0 <= b < 256) inp -> Z.of_nat (length inp) <= 65536 -> 0 <= left < 4294967296 ->
    InflateHead.inflate_hm InflateState.ivar_16 hooks st (ZIface.mkZCall inp left z) ZIface.Z_NO_FLUSH
      GzHeader.gz_header_zero g = Prog.MRet (((st', zr), hd'), g') ->
    Forall (fun b => 0 <= b < 256) (ZIface.zr_output zr) /\ wb st'.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvCall.



Definition gz_inflate_hm_olen_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (inp : list Z) (left : Z)
         (z : ZIface.zstrm) (g : St) (st' : InflateState.inflate_state) (zr : ZIface.ZRet) (hd' : GzHeader.gz_header)
         (g' : St),
    car4 st -> Z.of_nat (length inp) <= 65536 -> InflateInvCall.zcall_ok (ZIface.mkZCall inp left z) ->
    InflateHead.inflate_hm InflateState.ivar_16 hooks st (ZIface.mkZCall inp left z) ZIface.Z_NO_FLUSH
      GzHeader.gz_header_zero g = Prog.MRet (((st', zr), hd'), g') ->
    Z.of_nat (length (ZIface.zr_output zr)) <= left.



Definition zrng (z : ZIface.zstrm) : Prop :=
  0 <= ZIface.zs_total_in z < 2 ^ 64 /\ 0 <= ZIface.zs_total_out z < 2 ^ 64 /\ 0 <= ZIface.zs_adler z < 2 ^ 64
  /\ - 2 ^ 31 <= ZIface.zs_data_type z < 2 ^ 31.
Definition gz_init2_zrng_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (z : ZIface.zstrm) (g : St) (st : InflateState.inflate_state)
         (zr : ZIface.ZRet) (g' : St),
    Inflate.inflateInit2_m InflateState.ivar_16 hooks (ZIface.mkZCall [] 0 z) 31 g = Prog.MRet ((Some st, zr), g') ->
    zrng (ZIface.zr_strm zr).
Definition gz_resetH_zrng_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (z : ZIface.zstrm) (g : St)
         (st' : InflateState.inflate_state) (z' : ZIface.zstrm) (rc : Z) (g' : St),
    zrng z -> InflateSync.inflateResetH_m hooks st z g = Prog.MRet ((st', z', rc), g') -> zrng z'.
Definition gz_inflate_hm_zrng_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (inp : list Z) (left : Z)
         (z : ZIface.zstrm) (g : St) (st' : InflateState.inflate_state) (zr : ZIface.ZRet) (hd' : GzHeader.gz_header)
         (g' : St),
    car4 st -> Z.of_nat (length inp) <= 65536 -> InflateInvCall.zcall_ok (ZIface.mkZCall inp left z) ->
    InflateHead.inflate_hm InflateState.ivar_16 hooks st (ZIface.mkZCall inp left z) ZIface.Z_NO_FLUSH
      GzHeader.gz_header_zero g = Prog.MRet (((st', zr), hd'), g') ->
    zrng (ZIface.zr_strm zr).



Definition gz_inflate_hm_car_zc_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (inp : list Z) (left : Z)
         (z : ZIface.zstrm) (g : St) (st' : InflateState.inflate_state) (zr : ZIface.ZRet) (hd' : GzHeader.gz_header)
         (g' : St),
    car4 st -> Z.of_nat (length inp) <= 65536 -> InflateInvCall.zcall_ok (ZIface.mkZCall inp left z) ->
    InflateHead.inflate_hm InflateState.ivar_16 hooks st (ZIface.mkZCall inp left z) ZIface.Z_NO_FLUSH
      GzHeader.gz_header_zero g = Prog.MRet (((st', zr), hd'), g') ->
    car4 st'.
Definition gz_inflate_hm_wb_zc_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (inp : list Z) (left : Z)
         (z : ZIface.zstrm) (g : St) (st' : InflateState.inflate_state) (zr : ZIface.ZRet) (hd' : GzHeader.gz_header)
         (g' : St),
    wb st -> Z.of_nat (length inp) <= 65536 -> InflateInvCall.zcall_ok (ZIface.mkZCall inp left z) ->
    InflateHead.inflate_hm InflateState.ivar_16 hooks st (ZIface.mkZCall inp left z) ZIface.Z_NO_FLUSH
      GzHeader.gz_header_zero g = Prog.MRet (((st', zr), hd'), g') ->
    Forall (fun b => 0 <= b < 256) (ZIface.zr_output zr) /\ wb st'.

 
Definition gz_init2_sys_stmt : Prop :=
  forall (garb : Z -> Z -> Z) (z : ZIface.zstrm) (gh : ZHooksS.zgS) a (gh' : ZHooksS.zgS),
    Inflate.inflateInit2_m InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) (ZIface.mkZCall [] 0 z) 31 gh
      = Prog.MRet (a, gh') ->
    ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh.
Definition gz_resetH_sys_stmt : Prop :=
  forall (garb : Z -> Z -> Z) (st : InflateState.inflate_state) (z : ZIface.zstrm) (gh : ZHooksS.zgS) a
         (gh' : ZHooksS.zgS),
    InflateSync.inflateResetH_m (ZHooksS.gh_z (ZHooksS.hooksS garb)) st z gh = Prog.MRet (a, gh') ->
    ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh.
Definition gz_inflate_hm_sys_stmt : Prop :=
  forall (garb : Z -> Z -> Z) (st : InflateState.inflate_state) (inp : list Z) (left : Z) (z : ZIface.zstrm)
         (gh : ZHooksS.zgS) a (gh' : ZHooksS.zgS),
    InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) st (ZIface.mkZCall inp left z)
      ZIface.Z_NO_FLUSH GzHeader.gz_header_zero gh = Prog.MRet (a, gh') ->
    ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh.



Definition wq (st : InflateState.inflate_state) : Prop :=
  InflateState.is_wbits st = InflateState.is_reqbits st /\ InflateState.is_reqbits st <> 0.

Definition gz_init2_wq_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (z : ZIface.zstrm) (g : St) (st : InflateState.inflate_state)
         (zr : ZIface.ZRet) (g' : St),
    Inflate.inflateInit2_m InflateState.ivar_16 hooks (ZIface.mkZCall [] 0 z) 31 g = Prog.MRet ((Some st, zr), g') ->
    wq st.

Definition gz_resetH_wq_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (z : ZIface.zstrm) (g : St)
         (st' : InflateState.inflate_state) (z' : ZIface.zstrm) (rc : Z) (g' : St),
    wq st -> InflateSync.inflateResetH_m hooks st z g = Prog.MRet ((st', z', rc), g') -> wq st'.

 
Definition gz_inflate_hm_wbits_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (zc : ZIface.ZCall) (fl : Z)
         (hd : GzHeader.gz_header) (g : St) (st' : InflateState.inflate_state) (zr : ZIface.ZRet)
         (hd' : GzHeader.gz_header) (g' : St),
    InflateState.is_wbits st <> 0 ->
    InflateHead.inflate_hm InflateState.ivar_16 hooks st zc fl hd g = Prog.MRet (((st', zr), hd'), g') ->
    InflateState.is_wbits st' = InflateState.is_wbits st /\ InflateState.is_reqbits st' = InflateState.is_reqbits st.

 
Definition gz_inflate_hm_wq_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (inp : list Z) (left : Z)
         (z : ZIface.zstrm) (g : St) (st' : InflateState.inflate_state) (zr : ZIface.ZRet) (hd' : GzHeader.gz_header)
         (g' : St),
    wq st ->
    InflateHead.inflate_hm InflateState.ivar_16 hooks st (ZIface.mkZCall inp left z) ZIface.Z_NO_FLUSH
      GzHeader.gz_header_zero g = Prog.MRet (((st', zr), hd'), g') ->
    wq st'.



Definition deadst (st : InflateState.inflate_state) : bool :=
  (InflateState.is_mode st =? InflateState.BAD) || (InflateState.is_mode st =? InflateState.MEM)
  || (InflateState.is_mode st =? InflateState.SYNC)
  || ((InflateState.is_mode st =? InflateState.DICT) && (InflateState.is_havedict st =? 0))
  || Inflate.inflateStateCheck st.



Definition gz_inflate_hm_dead_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (zc : ZIface.ZCall) (fl : Z)
         (hd : GzHeader.gz_header) (g : St) (st' : InflateState.inflate_state) (zr : ZIface.ZRet)
         (hd' : GzHeader.gz_header) (g' : St),
    car4 st -> deadst st = true ->
    InflateHead.inflate_hm InflateState.ivar_16 hooks st zc fl hd g = Prog.MRet (((st', zr), hd'), g') ->
    ZIface.zr_output zr = [] /\ g' = g /\ deadst st' = true
    /\ In (ZIface.zr_rc zr) [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT].

 
Definition gz_inflate_hm_errdead_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (zc : ZIface.ZCall) (fl : Z)
         (hd : GzHeader.gz_header) (g : St) (st' : InflateState.inflate_state) (zr : ZIface.ZRet)
         (hd' : GzHeader.gz_header) (g' : St),
    InflateHead.inflate_hm InflateState.ivar_16 hooks st zc fl hd g = Prog.MRet (((st', zr), hd'), g') ->
    In (ZIface.zr_rc zr) [ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR; ZIface.Z_STREAM_ERROR; ZIface.Z_NEED_DICT] ->
    deadst st' = true.




Definition gz_init2_ui_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (z : ZIface.zstrm) (g : St) (st : InflateState.inflate_state)
         (zr : ZIface.ZRet) (g' : St),
    Inflate.inflateInit2_m InflateState.ivar_16 hooks (ZIface.mkZCall [] 0 z) 31 g = Prog.MRet ((Some st, zr), g') ->
    InflateInvCall.UI st.

Definition gz_resetH_ui_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (z : ZIface.zstrm) (g : St)
         (st' : InflateState.inflate_state) (z' : ZIface.zstrm) (rc : Z) (g' : St),
    car4 st -> InflateSync.inflateResetH_m hooks st z g = Prog.MRet ((st', z', rc), g') ->
    InflateInvCall.UI st'.

Definition gz_inflate_hm_ui_stmt : Prop :=
  forall (St : Type) (hooks : ZIface.zhooks St) (st : InflateState.inflate_state) (inp : list Z) (left : Z)
         (z : ZIface.zstrm) (g : St) (st' : InflateState.inflate_state) (zr : ZIface.ZRet) (hd' : GzHeader.gz_header)
         (g' : St),
    car4 st -> InflateInvCall.UI st -> Z.of_nat (length inp) <= 65536 ->
    InflateInvCall.zcall_ok (ZIface.mkZCall inp left z) ->
    InflateHead.inflate_hm InflateState.ivar_16 hooks st (ZIface.mkZCall inp left z) ZIface.Z_NO_FLUSH
      GzHeader.gz_header_zero g = Prog.MRet (((st', zr), hd'), g') ->
    InflateInvCall.UI st' /\ 0 <= ZIface.zr_consumed zr.
